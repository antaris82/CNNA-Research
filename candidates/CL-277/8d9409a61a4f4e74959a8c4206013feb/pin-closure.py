import hashlib,pathlib,subprocess,tomllib,csv,collections
W=pathlib.Path(__file__).parent
root=pathlib.Path.cwd()
base='6d26c3a84aa7da54c34390affc5c0fe96c9f4394'
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==base
index={}
for line in subprocess.check_output(['git','ls-files','-s'],text=True).splitlines():
 meta,path=line.split('\t',1);mode,sha,stage=meta.split();assert stage=='0';index[path]=(mode,sha)
dirs=sorted({x.get('srcDir','.') for x in tomllib.load(open('lakefile.toml','rb'))['lean_lib']})
mods={'SharedCost','SharedArchive','SharedRegressions','CalibratedBudget'}
rows=[];artifactrows=[]
def hashes(f):
 with f.open('rb') as r: return hashlib.file_digest(r,'sha256').hexdigest()
for m in sorted(set((W/'dependencies.log').read_text().splitlines())):
 if m in mods or m.split('.')[0] in ('Lean','Init','Std'):continue
 path=m.replace('.','/')+'.lean'
 matches=[pathlib.Path(d)/path for d in dirs if (pathlib.Path(d)/path).is_file()]
 assert len(matches)==1,(m,matches)
 f=matches[0];body=f.read_bytes();gitsha=hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()
 assert index[str(f)]==('100644',gitsha),(m,f)
 rows.append((m,str(f),gitsha,hashlib.sha256(body).hexdigest()))
 of=root/'.lake/build/lib/lean'/m.replace('.','/')
 for ext in ('.olean','.olean.private','.olean.server','.ilean'):
  a=of.with_suffix(ext)
  if ext=='.olean':assert a.is_file(),a
  if a.is_file():artifactrows.append((m,str(a.relative_to(root)),a.stat().st_size,hashes(a)))
def write_parts(name,header,rows,n=100):
 for i in range(0,len(rows),n):
  with (W/f'{name}-{i//n+1:02}.tsv').open('w') as f:
   writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(header);writer.writerows(rows[i:i+n])
write_parts('production-pins',['module','path','git_blob','sha256'],rows)
write_parts('artifact-pins',['module','path','bytes','sha256'],artifactrows)
print('canonical native production sources',len(rows),'exact blob and SHA256; cache artifacts',len(artifactrows),'SHA256')
print('axiom profiles',collections.Counter(line.rstrip().split('\t')[-1] for line in (W/'axioms-all.tsv').read_text().splitlines()))
