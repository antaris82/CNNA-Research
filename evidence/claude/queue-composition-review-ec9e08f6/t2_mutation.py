exec(open('/home/claude/qrev/indep.py').read())
import subprocess
BASE='8d9aee45f4916318da2904c3c5ccb50fb9757c4d'; SRC='f4aedb81593b0fcf565c09ade866e8fc3e1db3f7'; TGT='db8e1a05ad9233d49fe85fdf6833f9d380678f33'
BID='24bec6310187491baac6cd4b14b27907'; P=pub_commit(BID); PRE=g.parents(P)[0]
sealed=q.state_at(g,{q.CONTROL:PRE}); pub=q.state_at(g,{q.CONTROL:P}); real=pub['history'][-1]
item=real['batch']['items'][0]; realreq=q.read_json(g.file(item['envelope'],q.REQUEST),'r'); reallog=g.file(P,f'gates/{BID}.log')
T1=req('dot','89344521fd45479c8815119c1f1e6270'); T2=req('chatgpt','9ef9d2a66ba54db4be4040d258ea0562')
def commit(parent,files,modes={},delete=()):
    with tempfile.TemporaryDirectory() as t:
        env=dict(g.env,GIT_INDEX_FILE=t+'/i'); g.run('read-tree',parent,env=env)
        for p in delete: g.run('update-index','--force-remove',p,env=env)
        for p,d in files.items():
            b=g.text('hash-object','-w','--stdin',data=d); g.run('update-index','--add','--cacheinfo',f'{modes.get(p,"100644")},{b},{p}',env=env)
        return g.text('commit-tree',g.text('write-tree',env=env),'-p',parent,data=b'mutation\n')
ADD={p:g.file(TGT,p) for p,_,_,_ in g.changes(SRC,TGT)}
def forge(target,bind=None,mutate_receipt=None,log=None,seal_mut=None):
    r=dict(realreq,target=target); env=g.commit_files(target,{q.REQUEST:q.encode(r)},'env')
    def fix(b):
        b=copy.deepcopy(b); b['tip']=target
        b['items'][0].update(target=target,composed=target,envelope=env); b['intent']['envelope']=env if b['intent']['envelope']==item['envelope'] else b['intent']['envelope']
        return b
    s=copy.deepcopy(sealed); s['batch']=fix(s['batch'])
    if seal_mut: seal_mut(s)
    c1=g.commit_files(g.parents(PRE)[0],{q.STATE:q.encode(s)},'sealed',evidence=[env])
    L=(log or reallog).replace(TGT.encode(),target.encode()).replace(g.tree(TGT).encode(),g.tree(target).encode())
    rc=copy.deepcopy(real); rc['batch']=copy.deepcopy(s['batch']); rc['gate']=q.marker(L,'full',BASE,target,g.tree(target)); rc['gate_log_sha256']=q.sha256(L)
    if bind: bind(rc['acceptance_bindings'])
    if mutate_receipt: mutate_receipt(rc)
    s2=copy.deepcopy(s); s2['generation']+=1; s2['phase']='idle'; s2['batch']=None; s2['history'].append(rc)
    c2=g.commit_files(c1,{q.STATE:q.encode(s2),f'gates/{BID}.log':L},'publish')
    return {q.MAIN:target,q.CONTROL:c2}
def allowed(refs,x=T1): return lambda: q.composition_allowed(g,x,refs[q.MAIN],refs)
J=lambda p:json.loads(ADD[p])
MIG=[p for p in ADD if q.re.fullmatch(r'knowledge/config_migrations/\d{4}\.json',p)][0]; CAT=[p for p in ADD if q.CATALOGUE.fullmatch(p)][0]
RCP=sorted(p for p in ADD if q.re.fullmatch(r'knowledge/integrations/[0-9a-f]{32}\.json',p))
def tgt(ch={},src=SRC,modes={},delete=()): return commit(src,{**ADD,**ch},modes,delete)
realrefs={q.MAIN:TGT,q.CONTROL:P}
print('--- positive controls')
rec('real ticket CL-277 over real 0029','ACCEPT',allowed(realrefs)); rec('real ticket CL-327 over real 0029','ACCEPT',allowed(realrefs,T2))
rec('forged harness, unmutated content','ACCEPT',allowed(forge(tgt())))
print('--- context')
rec('no refs (old behaviour)','REFUSE',lambda:q.composition_allowed(g,T1,TGT))
rec('window only sealed, main still base','REFUSE',allowed({q.MAIN:BASE,q.CONTROL:PRE}) if False else (lambda:q.composition_allowed(g,T1,TGT,{q.MAIN:BASE,q.CONTROL:PRE})))
rec('main advanced but control still sealed','REFUSE',lambda:q.composition_allowed(g,T1,TGT,{q.MAIN:TGT,q.CONTROL:PRE}))
rec('control missing','REFUSE',lambda:q.composition_allowed(g,T1,TGT,{q.MAIN:TGT}))
print('--- content of the full window')
old='PHASE_III/Phase3_0266/'; oldfile=g.text('ls-tree','-r','--name-only',BASE,'--',old).splitlines()[0]
E={}
E['old Lean source edited']=tgt({oldfile:g.file(BASE,oldfile)+b'\n-- x\n'})
E['old Lean source deleted']=tgt(delete=[oldfile])
E['old event deleted']=tgt(delete=[g.text('ls-tree','-r','--name-only',BASE,'--','knowledge/events/dot').splitlines()[0]])
E['BASELINE.json changed']=tgt({'knowledge/BASELINE.json':g.file(BASE,'knowledge/BASELINE.json')+b'\n'})
E['queue policy changed']=tgt({q.POLICY:b'{"schema":1,"status":"active"} \n'})
E['gate script changed']=tgt({'knowledge/validate_event_publication.py':b'print(1)\n'})
E['unbound log in receipt directory']=tgt({RCP[0][:-5]+'/extra.log':b'x'})
E['unbound log in migration directory']=tgt({MIG[:-5]+'/extra.log':b'x'})
E['unregistered new Lean file']=tgt({'PHASE_III/Phase3_0267/Ghost.lean':b'def x := 1\n'})
E['report file added']=tgt({'knowledge/reports/x.md':b'x'})
E['event of integrator inside full']=tgt({'knowledge/events/chatgpt/'+'a'*32+'.json':q.encode(dict(id='a'*32,actor='chatgpt',type='change',state='open',change_id='CL-1'))})
E['second catalogue delta']=tgt({'knowledge/catalogue_events/chatgpt/'+'b'*32+'.json':q.encode(dict(J(CAT),id='b'*32))})
E['second migration file']=tgt({'knowledge/config_migrations/0030.json':ADD[MIG]})
E['evidence executable']=tgt(modes={MIG[:-5]+'/RUN.json':'100755'})
E['evidence symlink']=tgt(modes={MIG[:-5]+'/RUN.json':'120000'})
d=J(CAT); r0=d['tables']['module_queue']['insert'][0]; m=d['tables']['module_queue']['columns']; r0[m.index('module')]='Phase3_0266.Old'; r0[m.index('path')]=oldfile; r0[m.index('source_sha256')]=q.sha256(g.file(BASE,oldfile)); E['catalogue row for old module']=tgt({CAT:q.encode(d)})
d=J(CAT); d['tables']['anchors']['delete']=[['CNNA.x']]; E['catalogue deletes anchor']=tgt({CAT:q.encode(d)})
d=J(CAT); d['tables']['records']=dict(columns=['module','path','source_sha256'],insert=[],delete=[]); E['catalogue touches records table']=tgt({CAT:q.encode(d)})
d=J(CAT); d['tables']['anchors']['insert'][0][d['tables']['anchors']['columns'].index('source_sha256')]='0'*64; E['catalogue wrong source hash']=tgt({CAT:q.encode(d)})
d=J(MIG); d['modules'].pop(next(iter(d['modules']))); E['migration omits a module']=tgt({MIG:q.encode(d)})
d=J(MIG); d['host_commit']=BASE; E['migration host commit = base']=tgt({MIG:q.encode(d)})
d=J(MIG); d['host_commit']='f'*40; E['migration host commit unknown']=tgt({MIG:q.encode(d)})
d=J(MIG); d['before_commit']=SRC; E['migration wrong before_commit']=tgt({MIG:q.encode(d)})
E['migration evidence byte changed']=tgt({MIG[:-5]+'/environment.tsv':ADD[MIG[:-5]+'/environment.tsv']+b' '})
E['receipt removed']=commit(SRC,{k:v for k,v in ADD.items() if k!=RCP[0]})
for name,t in E.items():
    try: refs=forge(t)
    except Exception as e: rec(name+' [forge]','REFUSE',lambda:(_ for _ in ()).throw(e)); continue
    rec(name,'REFUSE',allowed(refs))
def rm(ch):
    d=J(RCP[0]); ch(d); raw=q.encode(d)
    return tgt({RCP[0]:raw}), q.sha256(raw)
def with_receipt(name,ch,also=None):
    t,h=rm(ch)
    def b(bs):
        for z in bs:
            if z['receipt']==RCP[0]:
                z['receipt_sha256']=h
                if also: also(z)
    rec(name,'REFUSE',allowed(forge(t,bind=b)))
print('--- receipts and roles (control binding adapted to the mutation)')
t,h=rm(lambda d:None)
rec('receipt re-encoded only, binding adapted','ACCEPT',allowed(forge(t,bind=lambda bs:[z.update(receipt_sha256=h) for z in bs if z['receipt']==RCP[0]])))
with_receipt('receipt not host-pass',lambda d:d.update(build_status='integrated_static'))
with_receipt('receipt other candidate digest',lambda d:d.update(candidate_sha256='1'*64),lambda z:z.update(candidate_sha256='1'*64))
with_receipt('receipt other task',lambda d:d.update(change_id='CL-277'))
with_receipt('receipt source commit = base',lambda d:d.update(source_commit=BASE))
with_receipt('receipt evidence empty',lambda d:d.update(evidence={}))
with_receipt('receipt evidence outside (old source)',lambda d:d['evidence'].update({oldfile:q.sha256(g.file(BASE,oldfile))}))
U=tgt()
rec('acceptor listed as author','REFUSE',allowed(forge(U,bind=lambda bs:bs[0].update(proof_authors=sorted(set(bs[0]['proof_authors'])|{bs[0]['acceptor']})))))
rec('binding names other acceptor','REFUSE',allowed(forge(U,bind=lambda bs:bs[0].update(acceptor='chatgpt'))))
rec('verifier is an author','REFUSE',allowed(forge(U,bind=lambda bs:bs[0].update(verifier=bs[0]['proof_authors'][0]))))
rec('one binding missing','REFUSE',allowed(forge(U,bind=lambda bs:bs.pop())))
rec('duplicated binding','REFUSE',allowed(forge(U,bind=lambda bs:bs.append(copy.deepcopy(bs[0])))))
print('--- control receipt')
rec('governed binding present','REFUSE',allowed(forge(U,mutate_receipt=lambda r:r.update(governed_data_bindings=[{'x':1}]))))
rec('log hash wrong','REFUSE',allowed(forge(U,mutate_receipt=lambda r:r.update(gate_log_sha256='0'*64))))
rec('outcome aborted','REFUSE',allowed(forge(U,mutate_receipt=lambda r:r.update(outcome='aborted'))))
rec('receipt batch differs from sealed batch','REFUSE',allowed(forge(U,mutate_receipt=lambda r:r['batch'].update(created_utc='2026-01-01T00:00:00+00:00'))))
print('--- incoming request side, real 0029')
def ev(actor,**k):
    i=q.uuid.uuid4().hex; e={'id':i,'actor':actor,'type':'change','task_protocol':2,**k}
    c=g.commit_files(BASE,{f'knowledge/events/{actor}/{i}.json':q.encode(e)},'inc'); return dict(kind='events',base=BASE,target=c)
bl=q.sha256(g.file(BASE,'knowledge/BASELINE.json')); b0=real['acceptance_bindings'][0]; r=json.loads(g.file(TGT,b0['receipt'])); acc=Path(b0['acceptance']).stem; cl=Path(b0['receipt']).stem
fr=dict(state='in_progress',base_commit=BASE,claim_baseline=bl)
rec('fresh unrelated reservation','ACCEPT',allowed(realrefs,ev('claude',change_id='CL-99999',**fr)))
rec('reservation of an integrated task','REFUSE',allowed(realrefs,ev('claude',change_id=r['change_id'],**fr)))
rec('reservation depending on integrated acceptance','REFUSE',allowed(realrefs,ev('claude',change_id='CL-99999',blocking_dependencies=[acc],**fr)))
rec('reservation depending on integrated claim','REFUSE',allowed(realrefs,ev('claude',change_id='CL-99999',blocking_dependencies=[cl],**fr)))
rec('reopen integrated task','REFUSE',allowed(realrefs,ev('claude',change_id=r['change_id'],state='open',previous=acc)))
rec('integrator event for unpublished receipt','REFUSE',allowed(realrefs,ev('chatgpt',change_id=r['change_id'],state='resolved_pending_review',claim_id=cl,previous=acc,integration_receipt=b0['receipt'],resolution_revision=b0['receipt_sha256'])))
rec('record review','REFUSE',allowed(realrefs,ev('claude',type='review',state='verified',target_id='P1',target_kind='paper')))
rec('verification/closure of another task','REFUSE',allowed(realrefs,ev('claude',change_id='CL-316',state='verified',resolution_revision='2'*64)))
rec('request base one commit earlier (older than window)','REFUSE',lambda:q.composition_allowed(g,dict(T1,base=g.parents(BASE)[0],target=g.commit_files(g.parents(BASE)[0],{'knowledge/events/claude/'+'c'*32+'.json':q.encode(dict(id='c'*32,actor='claude',type='change',task_protocol=2,change_id='CL-99999',**dict(fr,base_commit=g.parents(BASE)[0])))},'x')),TGT,realrefs))
dev=[o for o in OUT if o[1]!=o[2]]; print(f'TOTAL {len(OUT)} deviations {len(dev)}')
