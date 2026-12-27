import json,subprocess,re,sys
def show(c,p): return subprocess.run(['git','show',f'{c}:{p}'],capture_output=True,text=True,check=True).stdout
B,S='9f6ccdb12dbf8242e99b54270a8110268a1cfb63','cbd6cb0a0bee1f2dc66d96ed1a27d0441ab9c00e'
req=json.load(open('/tmp/claude-0/hr.json'))
new=set(req['new_modules'])
# lakefile
a=show(B,'lakefile.toml').splitlines(); b=show(S,'lakefile.toml').splitlines()
assert len(a)==len(b)
diffl=[i for i in range(len(a)) if a[i]!=b[i]]
print('lakefile changed lines',diffl)
for i in diffl:
    x,y=a[i],b[i]
    assert y.startswith(x[:-1]) and x.endswith(']') and y.endswith(']')
    added=y[len(x)-1:-1]
    names=re.findall(r'"([^"]+)"',added)
    assert added.startswith(','), added[:20]
    print(' added names',len(names), set(names)==new)
    # prefix context
    print(' lib line context', a[i-2:i])
# ExportDeps
a=show(B,'tools/export/ExportDeps_All.lean').splitlines(); b=show(S,'tools/export/ExportDeps_All.lean').splitlines()
import difflib
ops=[o for o in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes() if o[0]!='equal']
for o in ops:
    print(o[0],o[1:], a[o[1]:o[2]][:3], b[o[3]:o[4]][:2], '...', b[o[3]:o[4]][-1:] if o[4]>o[3] else '')
imps=[l for l in b if l.startswith('import ')]; 
added_imps=[l.split()[1] for l in b if l.startswith('import ') and l not in a]
print('added imports',len(added_imps),set(added_imps)==new, 'order==req.modules new order?')
# check new module paths
for m,p in req['new_modules'].items():
    assert p=='PHASE_III/'+m.replace('.','/')+'.lean',(m,p)
files=subprocess.run(['git','diff','--name-only','--diff-filter=A',B,S],capture_output=True,text=True).stdout.split()
print('added files == new paths', set(files)==set(req['new_modules'].values()))
