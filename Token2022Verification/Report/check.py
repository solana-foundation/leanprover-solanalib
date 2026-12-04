"""Validate report quotations, source identities, specification copies and local links."""

import hashlib
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit


REPORT = Path(__file__).resolve().parent
ROOT = REPORT.parents[1]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prose(text):
    return re.sub(r'^```[^\n]*\n.*?^```[ \t]*$', '', text, flags=re.M | re.S)


def anchors(text):
    found = set(re.findall(r'<a\s+id="([^"]+)"', text))
    seen = {}
    for heading in re.findall(r'^#{1,6}\s+(.+)$', prose(text), re.M):
        heading = re.sub(r'\[([^]]+)\]\([^)]*\)', r'\1', heading)
        slug = re.sub(r'[^\w\- ]', '', heading.lower()).replace(' ', '-')
        count = seen.get(slug, 0)
        found.add(slug + (f'-{count}' if count else ''))
        seen[slug] = count + 1
    return found


def check_source_inventory(reference, errors):
    path = ROOT / reference['file']
    if not path.is_file() or sha256(path) != reference['sha256']:
        errors.append('The source inventory has changed.')
        return
    record = json.loads(path.read_text())
    if record.get('schema_version') != 1:
        errors.append('Unsupported source inventory.')
        return
    sources = record['sources']
    names = {item['path'] for item in sources}
    if len(names) != len(sources):
        errors.append('Repeated file in source inventory.')
    for item in sources:
        source = ROOT / item['path']
        if not source.is_file() or sha256(source) != item['sha256']:
            errors.append(f"Source inventory hash mismatch: {item['path']}")
    for extension, count_key in [('.lean', 'lean_modules'), ('.rs', 'rust_sources')]:
        current = {path.relative_to(ROOT).as_posix()
                   for component in ('Math', 'Token2022Verification')
                   for path in (ROOT / component).rglob(f'*{extension}')
                   if not {'.lake', 'target'}.intersection(path.relative_to(ROOT).parts)}
        recorded = {name for name in names if name.endswith(extension)}
        if current != recorded or len(recorded) != record[count_key]:
            errors.append(f'The source inventory must cover every {extension} file in this development.')


def main():
    errors = []
    manifest = json.loads((REPORT / 'provenance.json').read_text())
    sources = manifest['sources']
    declarations = manifest['declarations']
    families = manifest['families']

    if len(families) != 9 or len({item['id'] for item in families}) != 9:
        errors.append('The verifier inventory must contain nine distinct families.')
    names = {item['name'] for item in declarations}
    if len(names) != len(declarations) or not declarations:
        errors.append('The declaration inventory must contain distinct theorem names.')
    for family in families:
        if set(family['obligations']) != set('ABCD'):
            errors.append(f"Incomplete A–D inventory for {family['id']}.")
        for label, references in family['obligations'].items():
            if not references or any(name not in names for name in references):
                errors.append(f"Unresolved {label} declaration for {family['id']}.")

    for relative, expected in sources.items():
        path = ROOT / relative
        if not path.is_file() or sha256(path) != expected:
            errors.append(f'Source hash mismatch: {relative}')

    catalog = (REPORT / 'theorems.md').read_text()
    pattern = r'<!-- statement:([^\n]+) -->\n```lean\n(.*?)\n```'
    blocks = re.findall(pattern, catalog, re.S)
    quoted = dict(blocks)
    theorem_links = dict(re.findall(r'The theorem \[`([^`]+)`\]\(([^)]+)\)', catalog))
    expected_anchors = {item['anchor'] for item in declarations}
    if len(blocks) != len(quoted) or set(quoted) != expected_anchors:
        errors.append('The statement blocks must match the declaration inventory.')
    if len(re.findall(r'^```lean$', catalog, re.M)) != len(blocks):
        errors.append('Every Lean quotation needs a source record.')
    for item in declarations:
        source = (ROOT / item['source']).read_text()
        start, end = item['start_character'], item['end_character']
        excerpt = source[start:end]
        if excerpt != quoted.get(item['anchor']):
            errors.append(f"Changed quotation: {item['anchor']}")
        if hashlib.sha256(excerpt.encode()).hexdigest() != item['signature_sha256']:
            errors.append(f"Signature hash mismatch: {item['name']}")
        if source.count('\n', 0, start) + 1 != item['first_line']:
            errors.append(f"Changed declaration line: {item['name']}")
        if source.count('\n', 0, end) + 1 != item['last_line']:
            errors.append(f"Changed final signature line: {item['name']}")
        if not source[end:].lstrip().startswith(':='):
            errors.append(f"Unexpected declaration boundary: {item['name']}")
        link = urlsplit(theorem_links.get(item['name'], ''))
        if ((REPORT / unquote(link.path)).resolve() != (ROOT / item['source']).resolve()
                or link.fragment != f"L{item['first_line']}"):
            errors.append(f"Changed theorem source link: {item['name']}")

    reference = manifest['validation_receipt']
    path = ROOT / reference['file']
    if not path.is_file() or sha256(path) != reference['sha256']:
        errors.append('The recorded validation receipt has changed.')
    else:
        validation = json.loads(path.read_text())
        for relative, expected in validation['runner_sources'].items():
            runner = ROOT / relative
            if not runner.is_file() or sha256(runner) != expected:
                errors.append(f'Comparison runner hash mismatch: {relative}')
        if validation['source_inventory'] != manifest['source_inventory']:
            errors.append('The validation receipt and report must use the same source inventory.')
        deployment = json.loads((ROOT / validation['target']['deployment_evidence']).read_text())
        expected = {'path': reference['file'], 'sha256': reference['sha256']}
        if deployment['validation_receipt'] != expected:
            errors.append('The deployment evidence must refer to the current validation receipt.')
    check_source_inventory(manifest['source_inventory'], errors)
    for item in manifest['specifications']:
        path = REPORT / item['file']
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != item['sha256']:
            errors.append(f"Changed specification: {item['file']}")
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        if blob != item['upstream_git_blob']:
            errors.append(f"Changed specification blob: {item['file']}")

    links = 0
    for document in sorted(REPORT.rglob('*.md')):
        text = prose(document.read_text())
        for match in re.finditer(r'\[[^\]\n]*\]\(([^\s)]+)\)', text):
            target = urlsplit(match[1])
            if target.scheme or target.netloc:
                continue
            path = (document.parent / unquote(target.path)).resolve() if target.path else document
            links += 1
            if not path.is_relative_to(ROOT) or not path.exists():
                errors.append(f'{document.name}: missing local link {match[1]}')
                continue
            fragment = unquote(target.fragment)
            if fragment and path.suffix == '.md' and fragment not in anchors(path.read_text()):
                errors.append(f'{document.name}: missing Markdown anchor {match[1]}')
            if fragment and path.suffix == '.lean':
                line = re.fullmatch(r'L([1-9][0-9]*)', fragment)
                if not line or int(line[1]) > len(path.read_text().splitlines()):
                    errors.append(f'{document.name}: invalid Lean line anchor {match[1]}')

    for error in errors:
        print(error)
    print(f'Checked {len(families)} verifier families, {len(declarations)} theorem quotations, '
          f'{len(sources)} source files, {len(manifest["specifications"])} specifications '
          f'and {links} local links; {len(errors)} errors.')
    return int(bool(errors))


if __name__ == '__main__':
    raise SystemExit(main())
