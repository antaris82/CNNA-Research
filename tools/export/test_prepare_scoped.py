#!/usr/bin/env python3
"""Python-only tests of recovered templates and scoped generation."""
import tempfile
from pathlib import Path
import unittest
import prepare_scoped as p

class ScopedTests(unittest.TestCase):
    def test_scoped_generation(self):
        with tempfile.TemporaryDirectory() as td:
            out=Path(td)/'generated'
            m=p.generate(p.ROOT,out,['Foundation.RealListSums','TreeAnalysis.SupremumScope'])
            self.assertEqual(m['status'],'PREPARED_NOT_EXECUTED')
            self.assertEqual(len(m['selected_modules']),2)
            source=(p.ROOT/'tools/export/ExportDeps_All.lean').read_text()
            imports=lambda s:[l for l in s.splitlines() if l.startswith('import ')]
            for name in ['EnvironmentScoped.lean','PremisesScoped.lean','DeclMetaScoped.lean']:
                self.assertEqual(imports((out/name).read_text()),imports(source))
            env=(out/'EnvironmentScoped.lean').read_text()
            self.assertEqual(p.ARRAY.search(env).group(),p.ARRAY.search(source).group())
            self.assertIn('let tProj := tAll.filter isProjectConst',env)
            self.assertIn('let vProj := vAll.filter isProjectConst',env)
            self.assertIn('if !isSelectedConst c then continue',env)
            self.assertIn('SCOPED PROJECT AXIOMS PASS:',env)
            self.assertNotIn('FULL PROJECT AXIOMS PASS:',env)
            self.assertNotIn('@MODS@',(out/'DeclMetaScoped.lean').read_text())
            self.assertIn('def exportProjectModules : Array Name', (out/'PremisesScoped.lean').read_text())
            with self.assertRaises(ValueError):p.generate(p.ROOT,out,['Foundation.RealListSums'])
    def test_reject_invalid_scope(self):
        with tempfile.TemporaryDirectory() as td:
            for names in [[],['NoSuchModule'],['Foundation.RealListSums']*2]:
                out=Path(td)/'not-created'
                with self.assertRaises(ValueError):p.generate(p.ROOT,out,names)
                self.assertFalse(out.exists())

if __name__=='__main__':unittest.main(verbosity=2)
