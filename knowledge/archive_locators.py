"""Resolve historical catalogue locators without changing record identity."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path(__file__).with_name('archive_locators.json')
PATTERN = re.compile(r'[\w./-]+\.(?:lean|md|tsv|json)')


def load():
    m = json.loads(MANIFEST.read_text())
    if m['schema'] != 1:
        raise ValueError('unsupported archive locator schema')
    return m


def references(record, manifest=None, root=ROOT):
    m = load() if manifest is None else manifest
    out=[]
    for path in dict.fromkeys(PATTERN.findall(record.get('locator') or '')):
        if (root/path).is_file() or (root/'knowledge/reports'/Path(path).name).is_file():
            continue
        hits=[e for e in m['entries'] if e['locator']==path and ('record_ids' not in e or record['id'] in e['record_ids'])]
        if len(hits)!=1 or not hits[0]['archive_member']:
            out.append(dict(locator=path,status='unresolved',archive=m['archive']))
            continue
        e=hits[0];relative=e['archive_member'].split('/',1)[1]
        q=root/relative
        if q.is_file():
            current_hash=hashlib.sha256(q.read_bytes()).hexdigest()
            status='working_tree_alias_identical' if current_hash==e['sha256'] else 'working_tree_alias_changed'
        else:
            status='archive_member_verified'
        out.append(dict(locator=path,status=status,archive=m['archive'],
                        archive_sha256=m['archive_sha256'],archive_member=e['archive_member'],
                        member_sha256=e['sha256'],resolved_path=relative if q.is_file() else None))
    return out
