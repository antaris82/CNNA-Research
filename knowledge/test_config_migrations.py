"""Synthetic negative/positive tests of the exact registration gate (no Lean run)."""
import unittest
import config_migrations as m
import json
import gzip
import subprocess
import tempfile
from pathlib import Path

OLD_LAKE='name = "T"\ndefaultTargets = ["T"]\n[[lean_lib]]\nname = "T"\nsrcDir = "Src"\nglobs = ["A", "B"]\n'
NEW_LAKE=OLD_LAKE.replace('"B"]','"B", "C"]')
OLD_EXPORT='import Lean\nimport A\n-- unchanged\n\ndef exportProjectModules : Array Name := #[\n  '+chr(96)+'A,\n  '+chr(96)+'B,\n]\n\ndef exportKindOf : Type := Nat\n'
NEW_EXPORT=OLD_EXPORT.replace('import A\n','import A\nimport C\n').replace(chr(96)+'B,\n]',chr(96)+'B,\n  '+chr(96)+'C\n]')


class MigrationTests(unittest.TestCase):
    def test_exact_addition(self):
        old,new=m.check_shape(OLD_LAKE,NEW_LAKE,OLD_EXPORT,NEW_EXPORT)
        self.assertEqual(old,{'A':'Src/A.lean','B':'Src/B.lean'})
        self.assertEqual(new,{'C':'Src/C.lean'})
        # The next addition may need to add the trailing separator comma.
        lake=NEW_LAKE.replace('"C"]','"C", "D"]')
        exp=NEW_EXPORT.replace('import C\n','import C\nimport D\n').replace(chr(96)+'C\n]',chr(96)+'C,\n  '+chr(96)+'D,\n]')
        self.assertEqual(m.check_shape(NEW_LAKE,lake,NEW_EXPORT,exp)[1],{'D':'Src/D.lean'})

    def test_preserved_historical_blank_line(self):
        old=OLD_EXPORT.replace(chr(96)+'A,\n',chr(96)+'A,\n\n')
        new=NEW_EXPORT.replace(chr(96)+'A,\n',chr(96)+'A,\n\n')
        self.assertEqual(m.check_shape(OLD_LAKE,NEW_LAKE,old,new)[1],{'C':'Src/C.lean'})
        with self.assertRaises(ValueError):
            m.check_shape(OLD_LAKE,NEW_LAKE,old,NEW_EXPORT)

    def test_lake_rejects_nonadditive(self):
        for bad in (NEW_LAKE.replace('"A", "B"','"B", "A"'),
                    NEW_LAKE.replace('srcDir = "Src"','srcDir = "Other"'),
                    NEW_LAKE.replace('"A", "B", "C"','"A", "C"'),
                    NEW_LAKE.replace('"C"]','"C", "A"]'),
                    NEW_LAKE.replace('name = "T"','name = "Changed"',1),
                    NEW_LAKE+'\n# unrelated edit\n'):
            with self.subTest(bad=bad),self.assertRaises(ValueError):
                m.check_shape(OLD_LAKE,bad,OLD_EXPORT,NEW_EXPORT)

    def test_exporter_rejects_nonadditive(self):
        for bad in (NEW_EXPORT.replace('import A\nimport C\n','import C\nimport A\n'),
                    NEW_EXPORT.replace('import C\n',''),
                    NEW_EXPORT.replace('import C\n','import D\n'),
                    NEW_EXPORT.replace(chr(96)+'C\n]',chr(96)+'D\n]'),
                    NEW_EXPORT.replace(':= Nat',':= Bool'),
                    NEW_EXPORT.replace('-- unchanged','-- changed')):
            with self.subTest(bad=bad),self.assertRaises(ValueError):
                m.check_shape(OLD_LAKE,NEW_LAKE,OLD_EXPORT,bad)

    def test_export_rows(self):
        row='C\ta\ttheorem\tA\tfalse\t[]\t1\t2\t\t\t\t'
        module='M\tA\tmodule\tA\t\t\t\t\t\t\t\t'
        text=m.HEADER+'\n'+module+'\n'+row+'\nSCOPED PROJECT AXIOMS PASS: 1 non-audit constants; 0 audit constants; 0 audit constants with Classical.choice\n'
        rows,mods=m.parse_export(text,raw=True)
        self.assertEqual(mods,{'A'})
        self.assertEqual(len(rows),1)
        for bad in (text.replace('PASS: 1','PASS: 2'),
                    text.replace('0 audit constants with','1 audit constants with'),
                    text.replace(row,row+'\n'+row),
                    text.replace(module,'')):
            with self.assertRaises(ValueError):m.parse_export(bad,raw=True)
        with self.assertRaises(ValueError):m.add_rows(dict(rows),rows)

    def test_full_synthetic_chain(self):
        # Synthetic evidence only, never persisted to the repository.
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            def write(path,content):
                p=root/path;p.parent.mkdir(parents=True,exist_ok=True)
                p.write_text(content)
                return p
            def git(*args):
                return subprocess.check_output(['git','-C',d,*args],stderr=subprocess.PIPE,text=True).strip()
            def commit():
                git('add','.');git('commit','-m','synthetic fixture');return git('rev-parse','HEAD')
            git('init','-b','main');git('config','user.name','Synthetic');git('config','user.email','synthetic@example.invalid')
            extra='\n  IO.println "record\\tname"\n    if isProjectModule m then\n    if !isProjectConst c then continue\n  IO.println "FULL PROJECT AXIOMS PASS:"\n'
            before_export=OLD_EXPORT+extra;after_export=NEW_EXPORT+extra
            write(m.LAKE,OLD_LAKE);write(m.EXPORTER,before_export)
            for name in ('A','B'):write('Src/'+name+'.lean','-- synthetic fixture\n')
            base={'source_config_hashes':{m.LAKE:m.digest(root/m.LAKE)},'exporter_sha256':m.digest(root/m.EXPORTER)}
            bp=write('knowledge/BASELINE.json',json.dumps(base))
            row_a='C\ta\ttheorem\tA\tfalse\t[]\t1\t2\t\t\t\t'
            row_b='C\tb\ttheorem\tB\tfalse\t[]\t1\t2\t\t\t\t'
            row_c='C\tc\ttheorem\tC\tfalse\t[]\t3\t4\t\t\ta\t'
            old=root/'knowledge/host0206/environment.tsv.gz';old.parent.mkdir(parents=True)
            with gzip.open(old,'wt') as f:f.write(m.HEADER+'\n'+row_a+'\n'+row_b+'\n')
            before=commit()
            write(m.LAKE,NEW_LAKE);write(m.EXPORTER,after_export)
            write('Src/C.lean','import A\n-- synthetic fixture\n')
            host=commit()
            folder=root/m.MIGRATIONS/'0001';folder.mkdir(parents=True)
            selected=['A','C']
            generated=m.expected_scoped(after_export,selected)
            def ev(name,body):return write(str(folder.relative_to(root)/name),body)
            ev('EnvironmentScoped.lean',generated)
            prep=dict(schema=1,status='PREPARED_NOT_EXECUTED',source_commit=host,worktree_clean=True,
                      selected_modules=selected,project_module_count=3,canonical_import_count=3,
                      canonical_exporter_sha256=m.digest(root/m.EXPORTER),
                      generated_sha256={'EnvironmentScoped.lean':m.sha(generated.encode())})
            ev('PREPARATION.json',json.dumps(prep))
            modules='\n'.join('M\t'+n+'\tmodule\t'+n+'\t\t\t\t\t\t\t\t' for n in selected)
            scoped=m.HEADER+'\n'+modules+'\n'+row_a+'\n'+row_c+'\nSCOPED PROJECT AXIOMS PASS: 2 non-audit constants; 0 audit constants; 0 audit constants with Classical.choice\n'
            ev('environment.tsv',scoped)
            ev('targeted_build.log','SYNTHETIC TEST ONLY\nBuild completed successfully (3 jobs).\nexit=0\n')
            ev('endpoint_probe.log',"SYNTHETIC TEST ONLY\n'c' does not depend on any axioms\nexit=0\n")
            ev('RUN.json',json.dumps(dict(schema=1,source_commit=host,build_exit=0,endpoint_exit=0,export_exit=0,commands=['synthetic build','synthetic probe','synthetic export'])))
            overlay=write('knowledge/integrations/'+'a'*32+'/environment_added.tsv',m.HEADER+'\n'+row_c+'\n')
            event=dict(schema=1,actor='claude',sequence=1,previous=None,baseline_sha256=m.digest(bp),
                       before_commit=before,host_commit=host,source_commit=host,old_hashes={m.LAKE:base['source_config_hashes'][m.LAKE],m.EXPORTER:base['exporter_sha256']},
                       new_hashes={p:m.digest(root/p) for p in (m.LAKE,m.EXPORTER)},modules={'C':'Src/C.lean'},
                       evidence={p.name:m.digest(p) for p in folder.iterdir()})
            manifest=write(m.MIGRATIONS+'/0001.json',json.dumps(event))
            self.assertEqual(m.active_hashes(root,base),event['new_hashes'])
            # Even a rehashed altered old kernel row is rejected.
            ev('environment.tsv',scoped.replace(row_a,row_a.replace('\t1\t2\t','\t1\t9\t')))
            event['evidence']['environment.tsv']=m.digest(folder/'environment.tsv');manifest.write_text(json.dumps(event))
            with self.assertRaisesRegex(ValueError,'old scoped constants'):m.active_hashes(root,base)
            ev('environment.tsv',scoped);event['evidence']['environment.tsv']=m.digest(folder/'environment.tsv');manifest.write_text(json.dumps(event))
            overlay.unlink()
            with self.assertRaisesRegex(ValueError,'integration overlays'):m.active_hashes(root,base)
            overlay.write_text(m.HEADER+'\n'+row_c+'\n')
            event['source_commit']=before;manifest.write_text(json.dumps(event))
            with self.assertRaisesRegex(ValueError,'integrated Lean sources'):m.active_hashes(root,base)
            event['source_commit']=host
            event['previous']='f'*64;manifest.write_text(json.dumps(event))
            with self.assertRaisesRegex(ValueError,'migration chain'):m.active_hashes(root,base)

    def test_empty_chain_and_bad_event(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);p=root/'knowledge/BASELINE.json';p.parent.mkdir()
            base={'source_config_hashes':{m.LAKE:'old'},'exporter_sha256':'export'}
            p.write_text(json.dumps(base))
            self.assertEqual(m.active_hashes(root,base),{m.LAKE:'old',m.EXPORTER:'export'})
            folder=root/m.MIGRATIONS;folder.mkdir()
            (folder/'0001.json').write_text('{}')
            with self.assertRaises(ValueError):m.active_hashes(root,base)


if __name__=='__main__':unittest.main()
