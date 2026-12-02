"""The warning gate must reject violations without changing literal test data."""
from contextlib import redirect_stderr, redirect_stdout
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('lint_style', Path(__file__).with_name('lint-style.py'))
lint = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lint)
HEADER = '''/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Solanalib Contributors
-/
'''


class StyleControls(unittest.TestCase):
    def messages(self, body):
        return [message for _, message in lint.violations(HEADER + body)]

    def test_long_line_is_an_error(self):
        self.assertTrue(self.messages('-- ' + 'x' * 101))

    def test_nested_comments_and_literals_are_not_lambda_syntax(self):
        self.assertEqual(self.messages('''import Init
/-! Notes: λ and $ are quoted syntax. -/
/- outer /- nested -/ λ -/
def utf8 := "λ $ data"
def character := 'λ'
def quote := "\\\"λ"
def «λ» := 1
'''), [])

    def test_lambda_and_application_are_rejected(self):
        self.assertTrue(self.messages('def f := λ x => x'))
        self.assertTrue(self.messages('def f := id $ 1'))

    def test_public_import_order_is_checked(self):
        self.assertTrue(self.messages('/-! Module. -/\npublic import Init\n'))

    def test_original_named_authorship_is_preserved(self):
        notice = HEADER.rstrip().replace('Authors: Solanalib Contributors', 'Authors: Kenny Lau')
        self.assertEqual(list(lint.violations(notice + '\nimport Init\n', notice)), [])
        changed = notice.replace('Kenny Lau', 'Someone Else') + '\nimport Init\n'
        self.assertIn('original source notice changed',
                      [message for _, message in lint.violations(changed, notice)])
        self.assertTrue(list(lint.violations(notice + '\nimport Init\n')))

    def test_an_empty_recorded_notice_does_not_bypass_headers(self):
        self.assertTrue(list(lint.violations('import Init\n', '')))

    def test_registered_files_have_no_header_and_keep_normal_style_checks(self):
        self.assertEqual(list(lint.violations('import Init\n', centrally_registered=True)), [])
        errors = list(lint.violations(HEADER + 'def f := λ x => x\n',
                                      centrally_registered=True))
        self.assertIn('per-file copyright header on centrally registered file',
                      [message for _, message in errors])
        self.assertIn("bare 'λ': use 'fun'", [message for _, message in errors])
        self.assertTrue(list(lint.violations('import Init\n')))

    def test_registration_requires_an_intact_archive_and_document(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = root / 'Solanalib/Example.lean'
            source.parent.mkdir()
            source.write_text('import Init\n')
            entry = {'path': source.relative_to(root).as_posix(), 'notice': HEADER,
                     'sha256': hashlib.sha256(HEADER.encode()).hexdigest()}
            archive = root / 'notices.json'
            archive.write_text(json.dumps({'schema_version': 1, 'entries': [entry]}))
            document = root / 'NOTICE.md'
            document.write_text(HEADER)
            with patch.object(lint, 'ROOT', root), redirect_stdout(io.StringIO()):
                self.assertEqual(lint.main(), 0)
                document.write_text('Original attribution was removed.\n')
                errors = io.StringIO()
                with redirect_stderr(errors):
                    self.assertEqual(lint.main(), 1)
                self.assertIn('Exact central notice missing', errors.getvalue())

    def test_registered_supporting_python_headers_are_also_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = root / 'tool.py'
            notice = '# Copyright (c) 2026 Harmonic. All rights reserved.\n'
            source.write_text('#!/usr/bin/env python3\n' + notice + 'print(1)\n')
            entry = {'path': source.name, 'notice': notice,
                     'sha256': hashlib.sha256(notice.encode()).hexdigest()}
            (root / 'notices.json').write_text(json.dumps({'schema_version': 1, 'entries': [entry]}))
            (root / 'NOTICE.md').write_text(notice)
            errors = io.StringIO()
            with patch.object(lint, 'ROOT', root), redirect_stderr(errors):
                self.assertEqual(lint.main(), 1)
            self.assertIn('tool.py:2: per-file copyright header', errors.getvalue())


if __name__ == '__main__':
    unittest.main()
