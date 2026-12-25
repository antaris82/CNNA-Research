import hashlib, pathlib, sys, tomllib, subprocess
C=pathlib.Path(sys.argv[1])
deps=(C/'dependencies.log').read_text().splitlines()
flat={line.split('\t')[0] for line in (C/'build-order.tsv').read_text().splitlines()}
dirs=sorted({x.get('srcDir','.') for x in tomllib.load(open('lakefile.toml','rb'))['lean_lib']})
base='a99521bdc2a29e6600c582cac4147a317f37398a'
current='f904a67a4f30476a6aecf5560bdcd3f1c4cdafd4'
rows=[]
for m in sorted(set(deps)):
 if m in flat:continue
 if m.split('.')[0] in ('Lean','Init','Std'):continue
 path=m.replace('.','/')+'.lean'
 matches=[pathlib.Path(d)/path for d in dirs if (pathlib.Path(d)/path).is_file()]
 assert len(matches)==1,(m,matches)
 f=matches[0]
 body=f.read_bytes()
 assert subprocess.check_output(['git','show',base+':'+str(f)])==body==subprocess.check_output(['git','show',current+':'+str(f)])==subprocess.check_output(['git','show','e43c4db46ade7de13253370d911426d110a5684b:'+str(f)]),(m,f)
 rows.append((hashlib.sha256(body).hexdigest(),m,str(f)))
for i in range(0,len(rows),200):
 (C/f'transitive-pins-{i//200+1:02}.tsv').write_text(''.join('\t'.join(r)+'\n' for r in rows[i:i+200]))
print('exact transitive production pins:',len(rows))
