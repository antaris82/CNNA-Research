#!/usr/bin/env python3
"""Read-only, revision-bound bootstrap for the scheduled ChatGPT reviewer.
Run after review.py rebuild and the static consistency gate. Never approves anything.
"""
import json
import sqlite3
import subprocess
import task_workflow as tasks
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DB = ROOT / 'knowledge/RESEARCH.sqlite'


def out(tag, value):
    print(tag, json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')))


def select_changes(c, actor='chatgpt'):
    # An unknown historical proof provenance is a review prerequisite, not approval.
    candidates=list(c.execute("""SELECT * FROM _review_changes
        WHERE status IN ('candidate_ready','candidate_verified','candidate_accepted',
                         'integration_blocked','resolved_pending_review','verified')
        ORDER BY CASE status WHEN 'verified' THEN 0
            WHEN 'resolved_pending_review' THEN 1 WHEN 'candidate_ready' THEN 2
            WHEN 'candidate_verified' THEN 3 WHEN 'candidate_accepted' THEN 4
            ELSE 5 END,id"""))
    def eligible(row):
        authors=tasks.effective_proof_authors(ROOT,dict(row))
        if authors is None: return False
        state=row['status']
        if state=='verified': return True  # administrative closure only
        if state=='candidate_accepted':
            d=dict(row)
            # If a legacy self-acceptance occurred while activation was pending,
            # route to independent re-verification/reacceptance, not integration.
            if 'candidate_acceptor' in d and not all(d.get(k) in tasks.AUTHORS and d[k] not in authors for k in ('candidate_verifier','candidate_acceptor')):
                return actor not in authors
            return bool(set(tasks.AUTHORS)-authors-{actor})
        if state=='resolved_pending_review': return actor not in authors and actor!=row['integrator']
        return actor not in authors
    return [r for r in candidates if eligible(r)]


def snapshot(c, head, actor='chatgpt'):
    c.row_factory = sqlite3.Row
    out('CNNA_HEAD', {'commit': head, 'schema': 1})
    conflicts = c.execute('SELECT count(*) FROM _review_conflicts').fetchone()[0]
    unbound = c.execute('SELECT count(*) FROM _review_status WHERE source_matches=0').fetchone()[0]
    out('CNNA_GATE', {'conflicts': conflicts, 'unbound': unbound})
    # Read-only author preflight: exact canonical row schema, head and task inventory.
    stamp = c.execute('SELECT base_sha256,head FROM _review_catalogue_head').fetchone()
    out('CNNA_CATALOGUE_HEAD', {'commit': head, **dict(stamp),
        'proof_obligations_columns': [r['name'] for r in c.execute('PRAGMA table_info(proof_obligations)')]})
    for r in c.execute("""SELECT p.*, ch.status AS workflow_status,
        ch.assignee AS workflow_assignee, ch.author AS workflow_author
        FROM proof_obligations p LEFT JOIN _review_changes ch ON ch.id=p.id
        ORDER BY p.id"""):
        out('CNNA_OBLIGATION', dict(r))
    for r in c.execute("""SELECT ch.id,ch.status,ch.assignee,ch.author,ch.description,ch.note
        FROM _review_changes ch LEFT JOIN proof_obligations p ON p.id=ch.id
        WHERE p.id IS NULL ORDER BY ch.id"""):
        out('CNNA_CHANGE_INDEX', dict(r))
    # Conflicted targets and stale evidence must never receive inherited approvals.
    profiles = list(c.execute("""SELECT s.*,r.topic,r.text,r.scope,r.literature
        FROM _review_status s JOIN records r ON s.target_kind='record' AND s.target_id=r.id
        WHERE r.kind='problem_profile' AND (
            s.release_status IN ('awaiting_countercheck','awaiting_initial','not_released',
              'awaiting_paper_classification','missing_proof_obligation','awaiting_paper_reassessment')
            OR s.paper_status IN ('missing_proof_obligation','awaiting_paper_reassessment'))
        ORDER BY CASE s.release_status WHEN 'awaiting_countercheck' THEN 0
            WHEN 'not_released' THEN 1 WHEN 'awaiting_initial' THEN 3 ELSE 2 END,s.target_id"""))
    changes = select_changes(c, actor)
    unknown=[r['id'] for r in c.execute("SELECT * FROM _review_changes WHERE status IN ('candidate_ready','candidate_verified','candidate_accepted','integration_blocked','resolved_pending_review','verified')") if tasks.effective_proof_authors(ROOT,dict(r)) is None]
    out('CNNA_PROVENANCE_BLOCKED', {'ids':unknown,'reason':'unmapped historical provenance; reopen and seal a new attempt'})
    out('CNNA_QUEUE', {'changes': [dict(x, effective_proof_authors=sorted(tasks.effective_proof_authors(ROOT,dict(x)))) for x in changes],
                       'profiles': [{'id':r['target_id'],'revision':r['revision'],
                                     'status':r['release_status'],'paper':r['paper_status']}
                                    for r in profiles]})
    for r in profiles:
        key=r['target_id']
        out('CNNA_PROFILE', dict(r))
        for a in c.execute("""SELECT a.anchor_id,a.path,a.line,a.end_line,a.statement,
                a.source_sha256,a.kernel_status,a.type_hash,a.value_hash,l.role
            FROM record_anchor_links l JOIN anchors a ON a.anchor_id=l.anchor_id
            WHERE l.record_id=? ORDER BY a.anchor_id""", (key,)):
            out('CNNA_ANCHOR', {'record':key,**dict(a)})
        for link in c.execute("""SELECT p.change_id,p.claim_scope,p.link_role,p.scope_reason,
              ch.status,ch.description FROM _review_paper_obligations p
              LEFT JOIN _review_changes ch ON ch.id=p.change_id WHERE p.record_id=?""",(key,)):
            out('CNNA_LINK', {'record':key,**dict(link)})
    out('CNNA_END', {'commit':head,'changes':len(changes),'profiles':len(profiles)})


if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--actor',choices=('dot','claude','chatgpt'),default='chatgpt')
    args=parser.parse_args()
    head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    with sqlite3.connect(f'file:{DB}?mode=ro', uri=True) as c:
        snapshot(c,head,args.actor)
