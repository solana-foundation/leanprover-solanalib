"""Attribution integrity, source scope, and provenance controls for central notices."""

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

import check_math
from central_notices import copyright_header_line, load_notices


ORIGINAL = '''/-
Copyright 2025 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo, Oliver Butterley
-/
'''
ADAPTED = '''/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Solanalib Contributors
-/
'''


class NoticeIntegrityTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.package = self.root / 'Math'
        self.source = self.package / 'Solanalib/Math/Example.lean'
        self.source.parent.mkdir(parents=True)
        self.source.write_text('import Init\n\ntheorem example : True := True.intro\n')
        self.entry = {
            'path': self.source.relative_to(self.root).as_posix(),
            'sha256': hashlib.sha256(ORIGINAL.encode()).hexdigest(),
            'notice': ORIGINAL,
        }
        self.archive = self.package / 'notices.json'
        self.document = self.package / 'NOTICE.md'
        self.document.write_text(ORIGINAL)
        self.write_entries([self.entry])
        self.provenance = {
            'schema_version': 2,
            'scope': 'Reviewed adopted mathematics.',
            'destination_lean': 'leanprover/lean4:v4.34.0',
            'files': [{
                'record_id': 'example-001',
                'source_notice': ORIGINAL.rstrip('\n'),
                'original_notice': ORIGINAL.rstrip('\n'),
                'destination': self.entry['path'],
                'destination_sha256': hashlib.sha256(self.source.read_bytes()).hexdigest(),
            }],
        }
        (self.root / 'lean-toolchain').write_text(self.provenance['destination_lean'] + '\n')
        self.write_provenance()

    def write_entries(self, entries):
        self.archive.write_text(json.dumps({'schema_version': 1, 'entries': entries}))

    def write_provenance(self):
        (self.package / 'provenance.json').write_text(json.dumps(self.provenance))

    def test_exact_original_attribution_is_valid_without_per_file_headers(self):
        self.assertEqual(load_notices(self.root), {self.entry['path']: ORIGINAL})
        self.assertEqual(check_math.check_provenance(self.root), (1, 1))

    def test_changed_author_or_header_newline_fails_exact_hash(self):
        for changed in (ORIGINAL.replace('Oliver Butterley', 'Someone Else'),
                        ORIGINAL.replace('\n', '\r\n')):
            with self.subTest(notice=changed):
                self.write_entries([{**self.entry, 'notice': changed}])
                with self.assertRaisesRegex(ValueError, 'Central notice hash changed'):
                    load_notices(self.root)

    def test_readable_notice_must_retain_exact_complete_archived_text(self):
        self.document.write_text(ORIGINAL.replace('Oliver Butterley', 'Someone Else'))
        with self.assertRaisesRegex(ValueError, 'Exact central notice missing'):
            load_notices(self.root)

    def test_invalid_paths_and_symlink_escapes_are_rejected(self):
        for path in ('../outside.lean', '/outside.lean', './Example.lean', 'a//b.lean',
                     'a/../b.lean', 'a\\b.lean', 'C:/outside.lean', 'a\x00b.lean'):
            with self.subTest(path=path):
                self.write_entries([{**self.entry, 'path': path}])
                with self.assertRaisesRegex(ValueError, 'Invalid central notice path'):
                    load_notices(self.root)
        with tempfile.TemporaryDirectory() as outside:
            (Path(outside) / 'Example.lean').write_text('import Init\n')
            (self.root / 'escape').symlink_to(outside, target_is_directory=True)
            self.write_entries([{**self.entry, 'path': 'escape/Example.lean'}])
            with self.assertRaisesRegex(ValueError, 'path leaves the repository'):
                load_notices(self.root)

    def test_missing_registered_files_are_rejected(self):
        self.source.unlink()
        with self.assertRaisesRegex(ValueError, 'Missing centrally registered file'):
            load_notices(self.root)

    def test_duplicate_registration_within_or_between_archives_is_rejected(self):
        self.write_entries([self.entry, self.entry])
        with self.assertRaisesRegex(ValueError, 'Duplicate central notice path'):
            load_notices(self.root)
        self.write_entries([self.entry])
        (self.root / 'notices.json').write_bytes(self.archive.read_bytes())
        (self.root / 'NOTICE.md').write_text(ORIGINAL)
        with self.assertRaisesRegex(ValueError, 'Duplicate central notice path'):
            load_notices(self.root)

    def test_empty_notices_and_unsupported_schemas_are_rejected(self):
        self.write_entries([{**self.entry, 'notice': '',
                             'sha256': hashlib.sha256(b'').hexdigest()}])
        with self.assertRaisesRegex(ValueError, 'Empty or invalid central notice'):
            load_notices(self.root)
        for version in (True, 2, '1'):
            with self.subTest(version=version):
                self.archive.write_text(json.dumps({'schema_version': version, 'entries': []}))
                with self.assertRaisesRegex(ValueError, 'Invalid central notice schema'):
                    load_notices(self.root)

    def test_every_owned_math_module_requires_its_own_registration(self):
        (self.source.parent / 'New.lean').write_text('import Init\n')
        with self.assertRaisesRegex(ValueError, 'central notice coverage changed'):
            check_math.check_provenance(self.root)

    def test_math_archive_cannot_claim_unrelated_modules(self):
        unrelated = self.root / 'Unrelated.lean'
        unrelated.write_text('import Init\n')
        self.write_entries([self.entry, {**self.entry, 'path': unrelated.name}])
        with self.assertRaisesRegex(ValueError, 'central notice coverage changed'):
            check_math.check_provenance(self.root)

    def test_provenance_notice_cannot_be_retained_only_under_another_path(self):
        other = self.source.with_name('Other.lean')
        other.write_text('import Init\n')
        self.write_entries([
            {**self.entry, 'notice': ADAPTED, 'sha256': hashlib.sha256(ADAPTED.encode()).hexdigest()},
            {**self.entry, 'path': other.relative_to(self.root).as_posix()},
        ])
        self.document.write_text(ORIGINAL + ADAPTED)
        with self.assertRaisesRegex(ValueError, 'Original notice missing from same-path'):
            check_math.check_provenance(self.root)
        del self.provenance['files'][0]['original_notice']
        self.write_provenance()
        with self.assertRaisesRegex(ValueError, 'Adopted source notice missing from same-path'):
            check_math.check_provenance(self.root)

    def test_all_sources_mapped_to_one_destination_keep_their_own_notices(self):
        second = deepcopy(self.provenance['files'][0])
        second.update(record_id='example-002', source_notice=ADAPTED.rstrip('\n'))
        self.provenance['files'].append(second)
        self.write_provenance()
        with self.assertRaisesRegex(ValueError, 'Adopted source notice missing from same-path'):
            check_math.check_provenance(self.root)
        combined = ORIGINAL + '\n' + ADAPTED
        self.write_entries([{**self.entry, 'notice': combined,
                             'sha256': hashlib.sha256(combined.encode()).hexdigest()}])
        self.document.write_text(combined)
        self.assertEqual(check_math.check_provenance(self.root), (2, 1))

    def test_public_source_revisions_and_hashes_are_checked(self):
        source = {'repository': 'https://example.org/mathematics.git',
                  'revision': 'a' * 40, 'path': 'Math/Example.lean', 'sha256': 'b' * 64}
        self.provenance['files'][0]['public_source'] = source
        self.write_provenance()
        self.assertEqual(check_math.check_provenance(self.root), (1, 1))
        for key, value, error in [('revision', 'main', 'revision is not immutable'),
                                  ('sha256', 'changed', 'Invalid public source hash')]:
            with self.subTest(key=key):
                self.provenance['files'][0]['public_source'] = {**source, key: value}
                self.write_provenance()
                with self.assertRaisesRegex(ValueError, error):
                    check_math.check_provenance(self.root)

    def test_unknown_provenance_fields_and_duplicate_identifiers_are_rejected(self):
        self.provenance['unreviewed_metadata'] = 'unexpected'
        self.write_provenance()
        with self.assertRaisesRegex(ValueError, 'Unexpected mathematics provenance fields'):
            check_math.check_provenance(self.root)
        del self.provenance['unreviewed_metadata']
        self.provenance['files'][0]['unreviewed_metadata'] = 'unexpected'
        self.write_provenance()
        with self.assertRaisesRegex(ValueError, 'Invalid mathematical adoption record fields'):
            check_math.check_provenance(self.root)
        del self.provenance['files'][0]['unreviewed_metadata']
        self.provenance['files'].append(deepcopy(self.provenance['files'][0]))
        self.write_provenance()
        with self.assertRaisesRegex(ValueError, 'Duplicate mathematical adoption identifier'):
            check_math.check_provenance(self.root)

    def test_existing_provenance_hash_and_pin_checks_remain_effective(self):
        self.source.write_text(self.source.read_text() + '\ntheorem changed : True := True.intro\n')
        with self.assertRaisesRegex(ValueError, 'Stale reviewed adoption hash'):
            check_math.check_provenance(self.root)
        self.provenance['destination_lean'] = 'leanprover/lean4:v4.35.0'
        self.write_provenance()
        with self.assertRaisesRegex(ValueError, 'current pinned Lean'):
            check_math.check_provenance(self.root)

    def test_reintroduced_per_file_notice_is_rejected(self):
        self.source.write_text(ORIGINAL + self.source.read_text())
        with self.assertRaisesRegex(ValueError, 'Per-file copyright header'):
            check_math.check_provenance(self.root)

    def test_notice_archiving_cannot_bypass_the_required_math_archive(self):
        self.archive.unlink()
        with self.assertRaises(FileNotFoundError):
            check_math.check_provenance(self.root)


class CopyrightHeaderTests(unittest.TestCase):
    def test_leading_comments_after_shebang_or_module_are_checked(self):
        for text in (ORIGINAL + 'import Init\n', 'module\n\n' + ORIGINAL + 'import Init\n',
                     '/-- Copyright owner. -/\nimport Init\n',
                     '/-! Copyright owner. -/\nimport Init\n',
                     '#!/usr/bin/env python3\n# Copyright owner\nprint(1)\n',
                     '// Copyright owner\nfn main() {}\n',
                     '//! Copyright owner\nfn main() {}\n',
                     '/// Copyright owner\nfn main() {}\n',
                     '/*\n * Copyright owner\n */\nfn main() {}\n'):
            with self.subTest(text=text):
                self.assertIsNotNone(copyright_header_line(text))

    def test_code_literals_and_later_documentation_are_not_headers(self):
        for text in ('def notice := "Copyright owner"\n',
                     'import Init\n/-- Copyright examples are documented here. -/\ndef x := 1\n',
                     '/-! Ordinary module documentation. -/\ndef x := 1\n',
                     '#!/usr/bin/env python3\nprint("Copyright owner")\n'):
            with self.subTest(text=text):
                self.assertIsNone(copyright_header_line(text))


if __name__ == '__main__':
    unittest.main()
