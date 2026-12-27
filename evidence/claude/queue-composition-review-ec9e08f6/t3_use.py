exec(open('/home/claude/qrev/indep.py').read())
TGT='db8e1a05ad9233d49fe85fdf6833f9d380678f33'; BUN='d1af740351351bc11f01505ed02118a27f7ca6ac'
P=pub_commit('24bec6310187491baac6cd4b14b27907'); refs={q.MAIN:TGT,q.CONTROL:P}
tip=TGT; items=[]
for a,t in (('dot','89344521fd45479c8815119c1f1e6270'),('chatgpt','9ef9d2a66ba54db4be4040d258ea0562')):
    x=req(a,t); t0=time.time(); c=q.compose(g,x,tip,refs); it={'kind':'events','base':x['base'],'target':x['target'],'parent':tip,'composed':c}; t1=time.time(); q.check_composition(g,it,refs); print('compose',a,round(t1-t0,1),'s  recheck',round(time.time()-t1,1),'s'); tip=c
print('own composed tree == bundle target tree:', g.tree(tip)==g.tree(BUN), g.tree(tip))
# benefit: every events request ever made whose base is the base of a published native window, not published on that base
used={}
for h in S['history']:
    if h['outcome']=='published':
        for i in h['batch']['items']: used[i['ref']]=(h['batch'],i)
print('--- requests that a native full window made stale')
for h in S['history']:
    b=h['batch']
    if b['mode']!='full' or h['outcome']!='published' or not h.get('acceptance_bindings'): continue
    R={q.MAIN:b['tip'],q.CONTROL:pub_commit(b['id'])}
    try: q.published_registration_footprint(g,b['base'],b['tip'],R)
    except q.QueueError: continue
    for ref in g.text('for-each-ref','--format=%(refname)','refs/remotes/origin/publication/inbox').splitlines():
        r='refs/heads/'+ref.removeprefix('refs/remotes/origin/'); env=env_of(r); x=q.read_json(g.file(env,q.REQUEST),r)
        if x['kind']!='events' or x['base']!=b['base'] or r in used: continue
        st=[json.loads(g.file(x['target'],p)) for p,_,_,_ in g.changes(x['base'],x['target']) if q.EVENT.fullmatch(p)]
        try: q.composition_allowed(g,x,b['tip'],R); v='WOULD COMPOSE'
        except q.QueueError as e: v='refresh: '+str(e)[15:120]
        print(b['tip'][:8],x['actor'],x['ticket'][:8],x['created_utc'][11:16],[(z.get('change_id'),z.get('state')) for z in st][:6],v)
