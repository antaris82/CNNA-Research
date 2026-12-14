"""Read-only presentation of append-only note errata; never affects decisions."""
import json


def all_notes(c):
    result = []
    for row in c.execute("""SELECT n.*, e.payload FROM _review_event_notes n
                          JOIN _review_events e ON e.id=n.event_id
                          ORDER BY n.event_id"""):
        item = dict(row)
        e = json.loads(item.pop('payload'))
        item['target_kind'] = e.get('target_kind')
        item['target_id'] = e.get('target_id')
        ids = []
        if e.get('change_id'):
            ids.append(e['change_id'])
        if e['type'] in ('open_change','followup_change') or (
                e['type']=='review' and e['state']=='changes_requested'):
            ids.append('CR-'+e['actor']+'-'+e['id'])
        item['change_ids'] = ids
        item['marker'] = '[corrected by erratum '+item['corrected_by']+'; original note kept in event '+item['event_id']+']'
        result.append(item)
    return result


def for_target(c, kind, key):
    linked = set()
    if kind == 'record':
        linked = {r[0] for r in c.execute(
            'SELECT change_id FROM _review_paper_obligations WHERE record_id=?', (key,))}
    return [n for n in all_notes(c)
            if (n['target_kind'], n['target_id']) == (kind, key)
            or linked.intersection(n['change_ids'])]


def for_change(notes, key):
    return [n for n in notes if key in n['change_ids']]
