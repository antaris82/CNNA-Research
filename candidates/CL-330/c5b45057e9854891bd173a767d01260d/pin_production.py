import hashlib, pathlib, sys, tomllib, subprocess, gzip, base64, json
C=pathlib.Path(sys.argv[1])
v=json.loads((C/'evidence-encoding.json').read_text())['dependencies.log']
raw=gzip.decompress(base64.b64decode(b''.join((C/p).read_bytes() for p in v['parts'])))
assert len(raw)==v['bytes'] and hashlib.sha256(raw).hexdigest()==v['sha256']
deps=raw.decode().splitlines()
flat={line.split('\t')[0] for line in (C/'build-order.tsv').read_text().splitlines()}
dirs=sorted({x.get('srcDir','.') for x in tomllib.load(open('lakefile.toml','rb'))['lean_lib']})
base='35e3d159fa911da1fb19f5e6af76d213fa8c396a'
current='681096fd63858eab969e300aa95fa3905cb1c069'
submission='028d19852b4b4320a85adb1cf2ea48ca9d2a0656'
rows=[]
for m in sorted(set(deps)):
 if m in flat:continue
 if m.split('.')[0] in ('Lean','Init','Std'):continue
 path=m.replace('.','/')+'.lean'
 matches=[pathlib.Path(d)/path for d in dirs if (pathlib.Path(d)/path).is_file()]
 assert len(matches)==1,(m,matches)
 f=matches[0]
 body=f.read_bytes()
 assert subprocess.check_output(['git','show',base+':'+str(f)])==body==subprocess.check_output(['git','show',current+':'+str(f)])==subprocess.check_output(['git','show',submission+':'+str(f)]),(m,f)
 rows.append((hashlib.sha256(body).hexdigest(),m,str(f)))
for i in range(0,len(rows),200):
 (C/f'transitive-pins-{i//200+1:02}.tsv').write_text(''.join('\t'.join(r)+'\n' for r in rows[i:i+200]))
print('exact transitive production pins:',len(rows))
