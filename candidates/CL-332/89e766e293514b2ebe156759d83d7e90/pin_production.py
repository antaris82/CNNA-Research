import pathlib,hashlib,subprocess,sys,tomllib,gzip,base64,json
C=pathlib.Path(sys.argv[1]).resolve(); R=pathlib.Path.cwd()
BASE='7627d73d9cad5b101892fc3852e9a79f43879569'
MAIN='6242870b6f3020a2dbeb5fb525de94f761d59d49'
if len(sys.argv)>2: raw=pathlib.Path(sys.argv[2]).read_bytes()
else:
    v=json.loads((C/'evidence-encoding.json').read_text())['dependencies.log']
    raw=gzip.decompress(base64.b64decode(b''.join((C/p).read_bytes() for p in v['parts'])))
    assert len(raw)==v['bytes'] and hashlib.sha256(raw).hexdigest()==v['sha256']
deps=raw.decode().splitlines()
flat=set((C/'build-order.txt').read_text().splitlines())
dirs=sorted({x.get('srcDir','.') for x in tomllib.load(open('lakefile.toml','rb'))['lean_lib']})
rows=[]
for m in sorted(set(deps)):
    if m in flat or m.split('.')[0] in ('Lean','Init','Std'):continue
    path=m.replace('.','/')+'.lean'
    matches=[pathlib.Path(d)/path for d in dirs if (pathlib.Path(d)/path).is_file()]
    assert len(matches)==1,(m,matches)
    f=matches[0];body=f.read_bytes()
    assert subprocess.check_output(['git','show',BASE+':'+str(f)])==body==subprocess.check_output(['git','show',MAIN+':'+str(f)]),(m,f)
    rows.append((hashlib.sha256(body).hexdigest(),m,str(f)))
for i in range(0,len(rows),150):
    (C/f'production-pins-{i//150+1:02}.tsv').write_text(''.join('\t'.join(r)+'\n' for r in rows[i:i+150]))
print('exact transitive production pins:',len(rows))
