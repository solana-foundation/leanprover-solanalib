"""Validate exact, centrally retained notices for explicitly registered source files."""

import hashlib
import json
from pathlib import Path, PurePosixPath, PureWindowsPath
import re


NOTICE_ARCHIVES = ('notices.json', 'Math/notices.json', 'Token2022Verification/notices.json')


def repository_path(root, relative):
    """Accept one canonical repository-relative path, with no symlink escape."""
    if (not isinstance(relative, str) or not relative or '\\' in relative
            or any(ord(character) < 0x20 for character in relative)
            or PurePosixPath(relative).is_absolute() or PureWindowsPath(relative).drive
            or any(part in ('', '.', '..') for part in relative.split('/'))):
        raise ValueError(f'Invalid central notice path: {relative!r}')
    root = Path(root).resolve()
    path = root / relative
    if not path.resolve().is_relative_to(root):
        raise ValueError(f'Central notice path leaves the repository: {relative}')
    return path


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f'Duplicate central notice JSON field: {key}')
        result[key] = value
    return result


def load_notices(root, archives=None, *, allow_missing_files=()):
    """Return path → exact notice after validating each archive and adjacent NOTICE.md.

    Default archives are optional so unrelated developments retain their existing
    header policy. An explicitly supplied archive is required. A generator may
    allow its own missing output files so regeneration can restore a deleted file.
    """
    root = Path(root).resolve()
    if archives is None:
        archives = [name for name in NOTICE_ARCHIVES if (root / name).exists()]
    missing_allowed = set(allow_missing_files)
    notices = {}
    resolved_paths = set()
    for name in archives:
        archive = repository_path(root, name)
        data = json.loads(archive.read_bytes(), object_pairs_hook=_unique_object)
        if (not isinstance(data, dict) or set(data) != {'schema_version', 'entries'}
                or type(data['schema_version']) is not int or data['schema_version'] != 1
                or not isinstance(data['entries'], list)):
            raise ValueError(f'Invalid central notice schema: {name}')
        document = archive.with_name('NOTICE.md').read_bytes().decode('utf-8')
        for entry in data['entries']:
            if not isinstance(entry, dict) or set(entry) != {'path', 'sha256', 'notice'}:
                raise ValueError(f'Invalid central notice entry: {name}')
            relative = entry['path']
            path = repository_path(root, relative)
            if relative in notices or path.resolve() in resolved_paths:
                raise ValueError(f'Duplicate central notice path: {relative}')
            if not path.is_file() and not (relative in missing_allowed and not path.exists()):
                raise ValueError(f'Missing centrally registered file: {relative}')
            notice = entry['notice']
            digest = entry['sha256']
            if not isinstance(notice, str) or not notice.strip():
                raise ValueError(f'Empty or invalid central notice: {relative}')
            if (not isinstance(digest, str) or not re.fullmatch(r'[0-9a-f]{64}', digest)
                    or hashlib.sha256(notice.encode('utf-8')).hexdigest() != digest):
                raise ValueError(f'Central notice hash changed: {relative}')
            if notice not in document:
                raise ValueError(f'Exact central notice missing from {archive.with_name("NOTICE.md")}: '
                                 f'{relative}')
            notices[relative] = notice
            resolved_paths.add(path.resolve())
    return notices


def copyright_header_line(text):
    """Find a copyright line in leading Lean, Python, or Rust comments.

    Skip a shebang and the optional Lean `module` command. Stop at substantive code,
    so quoted copyright examples and later documentation remain ordinary content.
    """
    cursor = 0
    if text.startswith('#!'):
        end = text.find('\n')
        cursor = len(text) if end < 0 else end + 1
    while cursor < len(text):
        while cursor < len(text) and text[cursor].isspace():
            cursor += 1
        module = re.match(r'module[ \t]*(?:\n|$)', text[cursor:])
        if module:
            cursor += module.end()
            continue
        line_comment = next((marker for marker in ('--', '//', '#')
                             if text.startswith(marker, cursor)), None)
        if line_comment is not None:
            start = cursor + len(line_comment)
            end = text.find('\n', start)
            end = len(text) if end < 0 else end
        elif text.startswith('/-', cursor) or text.startswith('/*', cursor):
            opener = text[cursor:cursor + 2]
            closer = '-/' if opener == '/-' else '*/'
            start = cursor + 2
            end = start
            depth = 1
            while end < len(text) and depth:
                if text.startswith(opener, end):
                    depth += 1
                    end += 2
                elif text.startswith(closer, end):
                    depth -= 1
                    end += 2
                else:
                    end += 1
        else:
            return None
        found = re.search(r'^[ \t]*(?:[-!/*][ \t]*)*(?:Copyright\b|©)',
                          text[start:end], re.M | re.I)
        if found:
            return text.count('\n', 0, start + found.start()) + 1
        cursor = end
    return None
