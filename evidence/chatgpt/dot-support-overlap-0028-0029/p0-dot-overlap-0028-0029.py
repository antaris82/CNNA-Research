import csv, json, subprocess, hashlib, collections, io, zipfile, re, pathlib
G=['git','--git-dir=restored.git']; sha=lambda b:hashlib.sha256(b).hexdigest(); body=lambda b:sha(b''.join(l for l in b.splitlines(keepends=True) if not l.startswith(b'import ')))
def get(r,p):return subprocess.check_output(G+['show',r+':'+p])
base='120d1c2125bb3b9bb9f0831f6783f1980e7092b3';dg='ed0f903f7d6ef3c16f76561d8d17ae25adec0f00';dh='edf903f7d801ef6e28c701ddf3788e5d767fb332';hist='4cdf6e3f827d80365bea7019fc6ecbe928d6efa5';dirg='evidence/dot/integration-prep-remaining-c2342beb/';dirh='evidence/dot/integration-prep-hgroup-c2342beb/'
arcroot='knowledge/reports/PAPER_E/two_channel_prototype/archive/';archives={}
for name,expected in [('Review-e43c4db4.zip','eaab13c0a61f13888201f3b088aed5cab1a9c1db72258dd77b74f8317476a54b'),('Predecessors.zip','4906700b4b4ae6c58aeb49ef7bb07b6f9fc6b9becb10b589ba088e015a40be4a')]:
 b=get(hist,arcroot+name);assert sha(b)==expected;archives[name]=zipfile.ZipFile(io.BytesIO(b))
by_body=collections.defaultdict(list);by_name=collections.defaultdict(list)
for i in [3,4]:
 h=json.load(open('cl-followup-source-commits.json'))['batches'][i-1];assert len(h['source_mapping'])==[40,51][i-3]
 for mod,m in h['source_mapping'].items():
  b=get(h['source_commit'],m['path']);o=get(h['source_commit'],m['origin']);assert sha(b)==m['mapped_sha256'] and sha(o)==m['original_sha256'];assert body(o)==body(b),(m['path'],m['origin']); row=dict(migration=25+i,module=mod,path=m['path'],source_sha256=sha(b),origin=m['origin'],origin_sha256=sha(o),body_sha256=body(b),host_commit=h['source_commit']);by_body[body(b)].append(row);by_name[mod.split('.')[-1]].append(row)
rows=[];counts={};errors=[]
for group,ref,folder,files in [('H',dh,dirh,['hgroup-mapping.tsv']),('E',dg,dirg,['egroup-mapping-1.tsv','egroup-mapping-2.tsv']),('R2',dg,dirg,['cl324-mapping-'+str(i)+'.tsv' for i in range(1,5)])]:
 c=collections.Counter();names=set()
 for file in files:
  for x in csv.DictReader(io.StringIO(get(ref,folder+file).decode()),delimiter='\t'):
   name=x.get('source_module') or x['module'];p=x.get('source_path') or x['source'];assert name not in names,(group,name);names.add(name);c['rows']+=1
   if ':' in p:
    r,path=p.split(':',1);b=archives[r].read(path) if r in archives else get(r,path)
   else:b=get(base,p)
   assert sha(b)==x['source_sha256'],(group,name,p,sha(b),x['source_sha256']);c['source_pins_ok']+=1
   matches=by_body[body(b)];name_matches=by_name[name];different=[m for m in name_matches if m['body_sha256']!=body(b)]
   if matches:
    assert len(matches)==1,(group,name,matches);m=matches[0]; exact=sha(b)==m['origin_sha256'] or sha(b)==m['source_sha256']; c['body_matches']+=1;c['exact_byte_origin_or_mapped']+=exact;c['support_body_matches']+=x['scope']=='required_support_not_production';c['target_body_matches']+=x['scope']=='new_target';c['already_productive_body_matches']+=x['scope']=='existing_body_match';rows.append(dict(group=group,source_module=name,owner=x['owner'],source_path=p,source_sha256=sha(b),scope=x['scope'],match='exact_origin_or_mapped' if exact else 'imports_only',planned=m))
   if different:
    c['same_name_different_body']+=1;rows.append(dict(group=group,source_module=name,owner=x['owner'],source_path=p,source_sha256=sha(b),scope=x['scope'],match='same_name_different_body_NO_SUBSTITUTION',body_sha256=body(b),planned=different))
 counts[group]=dict(c);print(group,counts[group],flush=True)
result=dict(base=base,host_sources=['46ff0c66c212d55cebba73b8a905f80ad51e5d0f','f3561cea5d39c96b0eaade3a90b4a29c61cf1cd0'],dot_evidence=[dh,dg],counts=counts,scope='Read-only exact source-byte and import-stripped-body matching against 91 planned 0028/0029 modules. Not publication, module substitutability, proof verification or new kernel evidence. Once both migrations canonical, verify actual imports/FQN/type/value/closure and accepted scope; never substitute same-name differing-body rows. Original archived bytes SHA-bound.',matches=rows)
pathlib.Path('p0-dot-overlap-0028-0029.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
