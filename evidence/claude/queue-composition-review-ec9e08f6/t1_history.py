exec(open('/home/claude/qrev/indep.py').read())
print('LIVE main',MAINR[:8],'control',CTL[:8],'gen',S['generation'])
print('--- every published full window, classified against live control')
for h in S['history']:
    b=h['batch']
    if b['mode']=='full' and h['outcome']=='published':
        native=any(p.startswith('knowledge/config_migrations/') for p,_,_,_ in g.changes(b['base'],b['tip']))
        rec(f"window {h['utc'][:16]} {b['base'][:8]}..{b['tip'][:8]} native={native}", 'ACCEPT' if native else 'REFUSE', lambda: q.published_registration_footprint(g,b["base"],b["tip"],{q.MAIN:b["tip"],q.CONTROL:pub_commit(b["id"])}))
