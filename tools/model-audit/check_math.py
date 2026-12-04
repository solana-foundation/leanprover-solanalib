#!/usr/bin/env python3
"""Build the reused mathematics and audit every owned declaration, including tactic support."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from central_notices import copyright_header_line, load_notices, repository_path

ROOT = Path(__file__).resolve().parents[2]
LIBRARIES = ('Solanalib.Math.Curve25519Dalek', 'Solanalib.Math.SolanaZkSdk')
CACHE_MODULES = (
    'Mathlib.Tactic', 'Mathlib.Algebra.Field.ZMod',
    'Mathlib.NumberTheory.LegendreSymbol.Basic', 'Mathlib.FieldTheory.Finite.Basic',
    'Mathlib.Algebra.BigOperators.ModEq', 'Mathlib.Algebra.Order.Ring.Star',
    'Mathlib.Analysis.Normed.Ring.Lemmas', 'Mathlib.Data.Int.Star',
    'Mathlib.Data.Nat.ChineseRemainder', 'Mathlib.Data.Nat.Totient',
    'Mathlib.Data.Finset.Pairwise',
)
AUDIT = r'''
import Lean.Util.CollectAxioms

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let modules := env.header.moduleNames.filter (Name.isPrefixOf `Solanalib.Math)
    let mut constants := 0
    let mut theorems := 0
    for (name, info) in env.constants.toList do
      let some moduleIndex := env.getModuleIdxFor? name | continue
      let moduleName := env.header.moduleNames[moduleIndex.toNat]!
      unless Name.isPrefixOf `Solanalib.Math moduleName do continue
      for axiomName in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      constants := constants + 1
      if info.isTheorem then theorems := theorems + 1
    if modules.isEmpty || constants == 0 || theorems == 0 then
      throwError "Empty mathematical proof audit"
    IO.println (Json.mkObj [
      ("audited_constants", toJson constants),
      ("audited_theorems", toJson theorems),
      ("audited_modules", toJson ((modules.qsort Name.lt).map Name.toString))]).compress
'''


def math_packages(root):
    return [root / component for component in ('Math', 'Token2022Verification')
            if (root / component / 'Solanalib/Math').is_dir()]


def check_provenance(root=None):
    root = ROOT if root is None else Path(root)
    packages = math_packages(root)
    if not packages:
        raise ValueError('Empty mathematical source inventory')
    counts = [_check_package_provenance(root, package) for package in packages]
    return tuple(sum(row[index] for row in counts) for index in (0, 1))


def _check_package_provenance(root, package):
    notices = load_notices(root, [(package / 'notices.json').relative_to(root).as_posix()])
    owned = {path.relative_to(root).as_posix(): path
             for path in (package / 'Solanalib/Math').rglob('*.lean')}
    if not owned:
        raise ValueError('Empty mathematical source inventory')
    if set(notices) != set(owned):
        missing = sorted(set(owned) - set(notices))
        extra = sorted(set(notices) - set(owned))
        raise ValueError(f'Mathematics central notice coverage changed: missing={missing}, extra={extra}')
    for relative, target in owned.items():
        if copyright_header_line(target.read_text()) is not None:
            raise ValueError('Per-file copyright header on centrally registered file: ' + relative)
    path = package / 'provenance.json'
    data = json.loads(path.read_text())
    if type(data.get('schema_version')) is not int or data['schema_version'] != 2:
        raise ValueError('Invalid mathematics provenance schema')
    if set(data) != {'schema_version', 'scope', 'destination_lean', 'files'}:
        raise ValueError('Unexpected mathematics provenance fields')
    if data['destination_lean'] != (root / 'lean-toolchain').read_text().strip():
        raise ValueError('Mathematics provenance does not name the current pinned Lean')
    destinations = set()
    records = set()
    for entry in data['files']:
        required = {'record_id', 'destination', 'destination_sha256'}
        optional = {'source_notice', 'original_notice', 'reuse', 'adaptation', 'public_source'}
        if not required <= set(entry) or set(entry) - required - optional:
            raise ValueError('Invalid mathematical adoption record fields')
        record = entry['record_id']
        if not isinstance(record, str) or not re.fullmatch(r'[a-z]+-[0-9]{3}', record):
            raise ValueError('Invalid mathematical adoption identifier')
        if record in records:
            raise ValueError('Duplicate mathematical adoption identifier: ' + record)
        records.add(record)
        source = entry.get('public_source')
        if source is not None:
            if not isinstance(source, dict) or set(source) != {'repository', 'revision', 'path', 'sha256'}:
                raise ValueError('Invalid public source record: ' + record)
            if not re.fullmatch(r'[0-9a-f]{64}', source['sha256']):
                raise ValueError('Invalid public source hash: ' + record)
            if not re.fullmatch(r'[0-9a-f]{40}', source['revision']):
                raise ValueError('Public source revision is not immutable: ' + record)
            if not source['repository'].startswith('https://') or not source['path']:
                raise ValueError('Invalid public source location: ' + record)
        target = repository_path(root, entry['destination'])
        if entry['destination'] not in owned:
            raise ValueError('Adopted destination is outside the mathematical inventory: '
                             + entry['destination'])
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != entry['destination_sha256']:
            raise ValueError('Stale reviewed adoption hash: ' + entry['destination'])
        notice = entry.get('original_notice')
        retained = notices[entry['destination']]
        if notice is not None and (not isinstance(notice, str) or not notice
                                   or notice + '\n' not in retained):
            raise ValueError('Original notice missing from same-path central archive: '
                             + entry['destination'])
        source_notice = entry.get('source_notice')
        if source_notice is not None and (not isinstance(source_notice, str) or not source_notice
                                          or source_notice + '\n' not in retained):
            raise ValueError('Adopted source notice missing from same-path central archive: '
                             + entry['destination'])
        destinations.add(entry['destination'])
    return len(data['files']), len(destinations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', action='store_true', help='Fetch the pinned Mathlib cache first')
    parser.add_argument('--no-build', action='store_true', help='Audit an already completed build')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    sources, destinations = check_provenance()
    if args.cache:
        subprocess.run(['lake', 'exe', 'cache', 'get', *CACHE_MODULES], cwd=ROOT, check=True)
    if not args.no_build:
        subprocess.run(['lake', '--wfail', 'build', *LIBRARIES], cwd=ROOT, check=True)
    modules = {'.'.join(path.relative_to(package).with_suffix('').parts): path
               for package in math_packages(ROOT)
               for path in sorted((package / 'Solanalib/Math').rglob('*.lean'))}
    with tempfile.TemporaryDirectory(prefix='solanalib-math-audit-') as temporary:
        probe = Path(temporary) / 'Audit.lean'
        probe.write_text(''.join('import ' + name + '\n' for name in modules) + AUDIT)
        result = subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', str(probe)],
                                cwd=ROOT, text=True, capture_output=True)
        if result.returncode:
            sys.stdout.write(result.stdout)
            sys.stderr.write(result.stderr)
            raise SystemExit(result.returncode)
    report = json.loads(result.stdout)
    if set(report['audited_modules']) != set(modules):
        raise ValueError('Proof audit does not cover the complete mathematical source inventory')
    report.update(status='passed', adopted_sources=sources, adopted_files=destinations)
    report['module_sha256'] = {name: hashlib.sha256(path.read_bytes()).hexdigest()
                               for name, path in modules.items()}
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(f"Mathematics: {report['audited_constants']} declarations and "
          f"{report['audited_theorems']} theorems across "
          f"{len(report['audited_modules'])} modules; only standard axioms")


if __name__ == '__main__':
    main()
