import pathlib as p,subprocess as s,hashlib,json,sqlite3,tomllib,re
db=sqlite3.connect('knowledge/RESEARCH.sqlite')
base='f904a67a4f30476a6aecf5560bdcd3f1c4cdafd4';replay='6e637766d431192270b5e96e78f8267e70931b4a'
for cl in ['CL-27','CL-320']:
 status,claim,digest=db.execute('select status,claim_id,candidate_digest from _review_changes where id=?',(cl,)).fetchone()
 assert status in ('closed','candidate_accepted')
 f=p.Path('candidates')/cl/claim/'MANIFEST.json';b=f.read_bytes()
 assert hashlib.sha256(b).hexdigest()==digest
 assert b==s.check_output(['git','show',base+':'+str(f)])==s.check_output(['git','show',replay+':'+str(f)])
 m=json.loads(b);assert all(hashlib.sha256((f.parent/rel).read_bytes()).hexdigest()==h for rel,h in m['files'].items())
 print(cl,status,claim,digest,len(m['files']),'verified complete manifest')
 if cl=='CL-320':
  rows=(f.parent/'statement_identity.tsv').read_text().splitlines()[1:]
  assert len(rows)==21 and all(r.split('\t')[-1]=='true' and r.split('\t')[1]==r.split('\t')[2] for r in rows)
  print('Existing accepted CL-320 statement-identity record: 21/21 exact; no new type equivalence claimed.')
cfg=tomllib.load(open('lakefile.toml','rb'))
roots={x.get('srcDir','.') for x in cfg['lean_lib']};prod=set()
for root in roots:
 for path in p.Path(root).rglob('*.lean'):
  if path.parts[0] in ('knowledge','candidates','.lake'):continue
  prod.add(path)
for path in prod:
 t=path.read_text(errors='replace')
 assert not re.search(r'^import\s+(?:\S*\.)?(?:NativeRingTactic|NativeRingMacro|RingStress|RingExamples)\b',t,re.M),path
print('No registered production source imports the historical or new tactic, examples, stress tests;',len(prod),'source paths checked.')
assert 'NativeRingMacro' not in open('lakefile.toml').read()
print('No macro tooling registered in lakefile.toml.')
