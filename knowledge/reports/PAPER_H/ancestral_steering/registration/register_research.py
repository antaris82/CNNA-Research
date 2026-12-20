from pathlib import Path
import sys, sqlite3, shutil, json
if sys.flags.optimize:
    raise SystemExit('Refuse optimized Python')
assert len(sys.argv)==3 and sys.argv[2] in ('all','after20','after24')
base, mode=sys.argv[1:]
here=Path(__file__).resolve().parent
sys.path.insert(0,str(Path('knowledge').resolve()))
import validate_review as v
assert v.git('rev-parse','HEAD')==base
assert not Path('knowledge/PUBLICATION_HOLD.json').exists()
file=here/('edited-'+base[:12]+'-'+mode+'.sqlite')
assert not file.exists()
all_rows=json.loads((here/'obligations_CL268-295.json').read_text())
new_rows=json.loads((here/'obligations_CL292-295.json').read_text())
assert len(all_rows)==28 and len(new_rows)==4 and new_rows==all_rows[-4:]
assert [r[0] for r in all_rows]==[f'CL-{i}' for i in range(268,296)]
n={'all':0,'after20':20,'after24':24}[mode]
rows=all_rows[n:]
args=['publish-delta',str(file),'--actor','chatgpt','--note',f'Paper H: register {rows[0][0]} through CL-295 ({len(rows)} obligations) after exact prior registration of {n} rows. Unsealed relative reference, conservation, ancestry steering, conditional realization, sign ambiguity and asymptotic response imbalance. No changes to existing claims, integration or release.']
v.check_review_args(*args)
shutil.copyfile('knowledge/RESEARCH.sqlite',file)
with sqlite3.connect(file) as db:
    for row in all_rows[:n]:
        assert db.execute('select * from proof_obligations where id=?',(row[0],)).fetchone()==tuple(row),row[0]
    for row in rows:
        assert db.execute('select count(*) from proof_obligations where id=?',(row[0],)).fetchone()==(0,),row[0]
        source=row[3].split('ChatGPT draft ')[-1]
        assert Path(source).is_file(),source
        db.execute('insert into proof_obligations values(?,?,?,?,?,?,?,?)',row)
v.run_review(*args)
