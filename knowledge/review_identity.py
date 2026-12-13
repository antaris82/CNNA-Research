"""Scoped catalogue identities. A source-bound host export is a prerequisite."""
import csv
import gzip
import hashlib
import json


def canonical(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(',', ':'))


def rev(x):
    return hashlib.sha256(canonical(x).encode()).hexdigest()


def _rows(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt', encoding='utf-8', newline='') as f:
        yield from csv.DictReader(f, delimiter='\t')


class KernelClosure:
    """Native kernel graph: the historical host export plus strictly additive
    integration deltas (knowledge/integrations/<claim>/environment_added.tsv).
    A delta may only add constants that are absent from the baseline and from
    every other delta; it can never replace or remove a baseline row."""
    def __init__(self, path, additive=()):
        self.nodes = {}
        self.added = {}
        for source in [path, *additive]:
            for row in _rows(source):
                if row['record'] != 'C':
                    continue
                n = row['name']
                if n in self.nodes:
                    raise ValueError(f'duplicate native constant {n}' + ('' if source == path else f' (non-additive delta {source})'))
                td = tuple(sorted(set(row['allTypeDeps'].split())))
                vd = tuple(sorted(set(row['allValueDeps'].split())))
                self.nodes[n] = (row['module'], row['kind'], row['internal'], row['levelParams'],
                                 row['typeHash'], row['valueHash'], td, vd)
                if source != path:
                    self.added[n] = str(source)
        if not self.nodes:
            raise ValueError('empty native environment')
        # SCC condensation gives a deterministic dependency fingerprint even
        # for mutually dependent inductive/recursor declarations. No component
        # index or traversal order enters the digest.
        adj={n:tuple(sorted((set(v[6])|set(v[7])) & self.nodes.keys())) for n,v in self.nodes.items()}
        reverse={n:[] for n in self.nodes}
        for n,ds in adj.items():
            for d in ds: reverse[d].append(n)
        seen=set();order=[]
        for n in adj:
            if n in seen: continue
            seen.add(n);stack=[(n,iter(adj[n]))]
            while stack:
                x,it=stack[-1];d=next(it,None)
                if d is None:
                    order.append(x);stack.pop()
                elif d not in seen:
                    seen.add(d);stack.append((d,iter(adj[d])))
        comp={};groups=[]
        for n in reversed(order):
            if n in comp: continue
            i=len(groups);comp[n]=i;members=[];todo=[n]
            while todo:
                x=todo.pop();members.append(x)
                for d in reverse[x]:
                    if d not in comp: comp[d]=i;todo.append(d)
            groups.append(sorted(members))
        fp={}
        for i in reversed(range(len(groups))):
            group=groups[i]
            outgoing=sorted({d for n in group for d in adj[n] if comp[d]!=i})
            fp[i]=rev(['native-scc-v2',[(n,self.nodes[n]) for n in group],[(d,fp[comp[d]]) for d in outgoing]])
        self.hashes={n:fp[i] for n,i in comp.items()}

    def digest(self, root):
        if root not in self.nodes:
            raise ValueError(f'missing native declaration {root}')
        return self.hashes[root]


def anchor_signature(a, graph, context):
    n=a['anchor_id'];v=graph.nodes.get(n)
    if a['layer']!='native' or not v or a['module']!=v[0] or a['type_hash']!=v[4] or a['value_hash']!=v[5]:
        return None
    # Source path/statement/excerpt are content. File-wide SHA, offsets and
    # host replay labels are provenance, checked independently by entities().
    if not a['statement'] or not a['source']:
        return None
    content={k:a[k] for k in ('anchor_id','layer','module','path','kind','statement','source')}
    return rev(['native-anchor-v2',context,content,graph.digest(n)])


def apply_scopes(c, result, root, meta_path):
    """Overlay conservative v1 identities only for explicitly bound scopes.

    Native anchor identity includes the exported transitive type/value graph.
    A record must opt into this scope: its claim must be fully supported by the
    linked anchors plus its own text/literature. Other records/modules stay v1.
    The v1 label of a migrated approval is reused only at its frozen v2 digest.
    """
    policy_path=root/'knowledge/review_scopes.json'
    if not policy_path.is_file():
        return result
    policy=json.loads(policy_path.read_text())
    if policy.get('schema')!=1 or not isinstance(policy.get('generation'),int):
        raise ValueError('invalid review scope policy')
    if not all(x[1] for x in result.values() if x[2]=='legacy_inventory'):
        return result # source mismatch remains fail closed
    meta=json.loads(meta_path.read_text())
    context=rev(['native-scope-context-v2',policy['generation'],meta['source_config_hashes'],meta['exporter_sha256']])
    graph=KernelClosure(root/'knowledge/host0206/environment.tsv.gz',
                        sorted((root/'knowledge/integrations').glob('*/environment_added.tsv')))
    signatures={}
    for a0 in c.execute('SELECT * FROM anchors'):
        a=dict(a0);key=('anchor',a['anchor_id']);old=result[key]
        s=anchor_signature(a,graph,context)
        if s and old[1]:
            signatures[a['anchor_id']]=s
            result[key]=(s,old[1],old[2])
    links={}
    for r0 in c.execute('SELECT * FROM record_anchor_links'):
        r=dict(r0);links.setdefault(r['record_id'],[]).append(r)
    lit={}
    for t in ('literature_evidence','literature_links','novelty_ledger_record_links'):
        for r0 in c.execute('SELECT * FROM '+t):
            r=dict(r0);lit.setdefault(r['record_id'],[]).append([t,r])
    ledger={r['ledger_id']:dict(r) for r in c.execute('SELECT * FROM novelty_ledger_v2')}
    bib={r['reference_id']:dict(r) for r in c.execute('SELECT * FROM bibliography')}
    for r0 in c.execute('SELECT * FROM records'):
        r=dict(r0);key=('record',r['id']);old=result[key];entry=policy.get('records',{}).get(r['id'],{})
        try: raw=json.loads(r.get('raw_json') or '{}')
        except (ValueError,TypeError): raw={}
        mode=entry.get('mode') or (raw.get('revision_scope') if isinstance(raw,dict) else None)
        if mode!='anchor_closure_v2' or not old[1]:
            continue
        ll=links.get(r['id'],[])
        if not ll or any(x['anchor_id'] not in signatures for x in ll):
            continue
        l=lit.get(r['id'],[])
        detail=[ledger.get(x[1].get('ledger_id')) if x[0]=='novelty_ledger_record_links' else bib.get(x[1].get('reference_id')) for x in l]
        s=rev(['native-record-v2',context,r,sorted(ll,key=canonical),sorted((x['anchor_id'],signatures[x['anchor_id']]) for x in ll),sorted(l,key=canonical),sorted(detail,key=canonical)])
        if entry.get('semantic_revision')==s and entry.get('legacy_revision'):
            s=entry['legacy_revision']
        result[key]=(s,old[1],old[2])
    return result
