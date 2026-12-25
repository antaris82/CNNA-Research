import hashlib,pathlib,sys,tomllib,subprocess
c=pathlib.Path(sys.argv[1])
mods=set()
for f in ['deps-native.log','deps-historical.log','deps-study.log']:mods.update((c/f).read_text().splitlines())
local=set((c/'historical-order.txt').read_text().splitlines())|{x.split('\t')[0] for x in (c/'study-order.tsv').read_text().splitlines()}|{'RingExamples','RingStress','NativeRingMacro'}
dirs={x.get('srcDir','.') for x in tomllib.load(open('lakefile.toml','rb'))['lean_lib']}
base='f904a67a4f30476a6aecf5560bdcd3f1c4cdafd4';cur='6e637766d431192270b5e96e78f8267e70931b4a';original='acdaca406e29d364f2032593118a9eb1d71076fd'
rows=[]
for m in sorted(mods):
 if m in local or m.split('.')[0] in ('Lean','Init','Std'):continue
 f=m.replace('.','/')+'.lean'
 matches=[pathlib.Path(d)/f for d in dirs if (pathlib.Path(d)/f).is_file()]
 assert len(matches)==1,(m,matches)
 p=matches[0]; b=p.read_bytes()
 assert b==subprocess.check_output(['git','show',base+':'+str(p)])==subprocess.check_output(['git','show',cur+':'+str(p)])==subprocess.check_output(['git','show',original+':'+str(p)]),(m,p)
 rows.append((hashlib.sha256(b).hexdigest(),m,str(p)))
for i in range(0,len(rows),200):
 (c/f'production-pins-{i//200+1:02}.tsv').write_text(''.join('\t'.join(r)+'\n' for r in rows[i:i+200]))
print('Exact production support source pins:',len(rows))
