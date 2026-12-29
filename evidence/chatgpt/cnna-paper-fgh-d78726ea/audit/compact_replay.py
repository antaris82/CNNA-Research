"""Low-memory catalogue materialisation. Run at the checkout root."""
from pathlib import Path
import sys, inspect, resource, gc
sys.path.insert(0,str(Path('knowledge').resolve()))
import review,review_identity
def edit(mod,fn,subs):
    body=inspect.getsource(fn)
    for a,b in subs:
        assert body.count(a)==1
        body=body.replace(a,b)
    exec(compile(body,'<in-memory optimisation>','exec'),mod.__dict__)
review_identity.intern=sys.intern
import config_migrations as cm
cm.intern=sys.intern
edit(cm,cm.parse_export,[
    ("require(text.splitlines() and text.splitlines()[0]==HEADER,", "lines=iter(text.splitlines() if isinstance(text,str) else (x.rstrip('\\r\\n') for x in text))\n    require(next(lines,None)==HEADER,"),
    ("for line in text.splitlines()[1:]:", "for line in lines:"),
    ("tuple(line.split('\\t'))","tuple(map(intern,line.split('\\t')))")])
edit(cm,cm.prior_rows,[("parse_export(f.read())","parse_export(f)")])
edit(review_identity,review_identity.KernelClosure,[
    ("n = row['name']", "n = intern(row['name'])"),
    ("set(row['allTypeDeps'].split())", "set(map(intern,row['allTypeDeps'].split()))"),
    ("set(row['allValueDeps'].split())", "set(map(intern,row['allValueDeps'].split()))"),
    ("(row['module'], row['kind'], row['internal'], row['levelParams'],", "(intern(row['module']), intern(row['kind']), intern(row['internal']), intern(row['levelParams']),"),
    ("comp={};groups=[]","del seen;comp={};groups=[]"),
    ("fp={}","del reverse,order;fp={}")])
edit(review,review.entities,[("anchors = {r['anchor_id']: r for r in rows(c, 'SELECT * FROM anchors')}","anchors = ((r['anchor_id'], dict(r)) for r in c.execute('SELECT * FROM anchors'))"),("in anchors.items():","in anchors:"),("return review_identity.apply_scopes","del anchors, modules, links, lit, ledger, bibliography\n    return review_identity.apply_scopes")])
def track(f):
    def run(*a,**kw):
        print(f.__name__,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        out=f(*a,**kw)
        print("done",f.__name__,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        return out
    return run
for m,k in [(review,"apply_catalogue"),(review,"entities"),(review_identity,"apply_scopes"),(review_identity,"KernelClosure"),(review,"read_events"),(review,"replay")]:setattr(m,k,track(getattr(m,k)))
review.rebuild()
print('peak KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
