"""Revision-bound paper eligibility; catalogue review is not publication approval."""
import json
import re
from pathlib import Path

POLICY = Path(__file__).with_name('paper_scope.json')


def load():
    data = json.loads(POLICY.read_text())
    if data.get('schema') != 1 or not isinstance(data.get('profiles'), dict):
        raise ValueError('invalid paper scope policy')
    for key, entry in data['profiles'].items():
        if not re.fullmatch(r'P[0-9]+', key) or not re.fullmatch(r'[0-9a-f]{64}', entry.get('revision', '')):
            raise ValueError('invalid paper scope identity: '+key)
        classification = entry.get('classification')
        obligations = entry.get('obligations')
        if (classification not in {'native_complete', 'open_proof_obligation'}
                or not isinstance(obligations, dict)
                or bool(obligations) != (classification == 'open_proof_obligation')
                or not isinstance(entry.get('note'), str) or not entry['note'].strip()
                or any(not isinstance(k, str) or not isinstance(v, str) or not v.strip()
                       for k, v in obligations.items())):
            raise ValueError('invalid paper claim classification: '+key)
    return data['profiles']


def profile_ids(problem):
    """Legacy obligation problem fields contain individual IDs, lists and ranges."""
    ids = set()
    for m in re.finditer(r'(?<![A-Za-z0-9])P(\d+)(?:-P(\d+))?(?![A-Za-z0-9])', problem or ''):
        a, b = m.groups()
        if b is None:
            ids.add('P'+a)
        else:
            width = max(len(a), len(b))
            ids.update('P'+str(i).zfill(width) for i in range(int(a), int(b)+1))
    return ids


def assessment(key, revision, review_state, identity, policy, canonical_links, changes):
    """Return paper status and exact task links. Never upgrade stale or mixed claims."""
    entry = policy.get(key)
    current = entry is not None and entry['revision'] == revision
    links = dict(canonical_links)
    if current:
        links.update(entry['obligations'])
    note = entry['note'] if current else 'No classification of this exact revision.'
    if review_state in {'conflict', 'source_mismatch', 'not_released'}:
        return review_state, links, note
    if any(cid not in changes for cid in links):
        return 'missing_proof_obligation', links, note
    if any(changes[cid]['status'] != 'closed' for cid in links):
        return 'open_proof_obligation', links, note
    if not current:
        return 'awaiting_paper_classification', links, note
    if entry['classification'] != 'native_complete':
        return 'awaiting_paper_reassessment', links, note
    if tuple(identity[:2]) != ('anchor_closure_v2', 'complete'):
        return 'paper_evidence_incomplete', links, note
    if review_state != 'released':
        return 'awaiting_catalogue_review', links, note
    return 'released', links, note
