#!/usr/bin/env python3
"""Textual Lean conventions across all root-owned libraries."""
import json
from pathlib import Path
import re
import sys

from lean_source import code_only

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools/model-audit'))
from central_notices import copyright_header_line, load_notices


def lean_files(root=None):
    root = ROOT if root is None else Path(root)
    packages = [root, root / 'examples', root / 'Math', root / 'Token2022Verification',
                root / 'Math/Conformance', root / 'Token2022Verification/Conformance',
                *sorted((root / 'packages').glob('*'))]
    packages += sorted((root / 'tools').glob('*conformance'))
    for package in packages:
        for name in ('Solanalib', 'SolanalibTest'):
            aggregate = package / (name + '.lean')
            if aggregate.is_file():
                yield aggregate
            yield from sorted((package / name).rglob('*.lean'))


def original_notices(root=None):
    root = ROOT if root is None else Path(root)
    paths = [root / component / 'provenance.json' for component in ('Math', 'Token2022Verification')]
    return {entry['destination']: entry['original_notice']
            for path in paths if path.is_file()
            for entry in json.loads(path.read_text())['files'] if 'original_notice' in entry}


def violations(text, original_notice=None, *, centrally_registered=False):
    header = '\n'.join(text.splitlines()[:6])
    if centrally_registered:
        line = copyright_header_line(text)
        if line is not None:
            yield line, 'per-file copyright header on centrally registered file'
    elif original_notice is not None:
        if not original_notice.startswith('/-\nCopyright') or not original_notice.endswith('-/'):
            yield 1, 'invalid recorded source notice'
        if not text.startswith(original_notice + '\n'):
            yield 1, 'original source notice changed'
    else:
        for pattern, message in (
            (r'^Copyright \(c\) [0-9]{4} .* All rights reserved\.$', 'missing copyright owner'),
            (r'^Authors: .* Contributors$', 'missing Authors: <Project> Contributors'),
            (r'^Released under Apache 2\.0 license', 'missing Apache 2.0 license line'),
        ):
            if not re.search(pattern, header, re.M):
                yield 1, message
    for line, original in enumerate(text.splitlines(), 1):
        if len(original) > 100 and not re.search(r'https?://', original):
            yield line, f'line exceeds 100 chars ({len(original)})'
    code = code_only(text)
    for line, body in enumerate(code.splitlines(), 1):
        if re.search(r'(?<![\w])λ(?![\w])', body):
            yield line, "bare 'λ': use 'fun'"
        if re.search(r'(?<!\S)\$(?!\S)', body):
            yield line, "'$' application: use '<|' or '|>'"
    # A module doc command is executable syntax; imports must precede it.
    docs = re.search(r'^/-!', text, re.M)
    imports = list(re.finditer(r'^(?:public )?(?:meta )?import(?: all)?\s', code, re.M))
    if docs and imports and docs.start() < imports[-1].start():
        yield text.count('\n', 0, docs.start()) + 1, 'module docstring precedes imports'


def main():
    errors = 0
    paths = list(lean_files())
    try:
        notices = original_notices()
        central = load_notices(ROOT)
    except (OSError, ValueError) as error:
        print(f'lint-style: {error}', file=sys.stderr)
        return 1
    visited = set()
    for path in paths:
        relative = path.relative_to(ROOT).as_posix()
        visited.add(relative)
        for line, message in violations(path.read_text(), notices.get(relative),
                                        centrally_registered=relative in central):
            print(f'{relative}:{line}: {message}', file=sys.stderr)
            errors += 1
    # The same registration also covers supporting Python and Rust source files.
    for relative in sorted(set(central) - visited):
        line = copyright_header_line((ROOT / relative).read_text())
        if line is not None:
            print(f'{relative}:{line}: per-file copyright header on centrally registered file',
                  file=sys.stderr)
            errors += 1
    if not errors:
        print(f'lint-style: {len(paths)} files OK')
    return int(bool(errors))


if __name__ == '__main__':
    raise SystemExit(main())
