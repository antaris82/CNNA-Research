"""Common time labels for two precomputed schedules. No jitter law or herald."""
from pause_recheck import check, contacts
from variable_check import replay

def compare(events, lag):
    a = {t:k for t,k,_,i in events if i==0}
    b = {t+lag:k for t,k,_,i in events if i==1}
    check((len(a),len(b)) == (2999,3000))
    matches = sorted(a.keys() & b.keys())
    check(all(a[t]!=b[t] for t in matches))
    if not lag:
        nearest = min((abs(t-u),u,t) for u in a for t in range(u-20,u+21) if t in b)
        check(nearest[0] <= 20)
        print("minimum absolute A/B separation, witness t_A, t_B:", *nearest)
    print("B flight minus A", lag, "equal raw indices",len(matches),
          "first t, k_A, k_B", (matches[0],a[matches[0]],b[matches[0]]) if matches else None)
    if lag:
        check(not (a.keys() & {t-lag for t in b}))

if __name__ == "__main__":
    rows=list(contacts(6000,96))
    for transfer in (False,True):
        plan=[max(int(transfer),e[1]) if e else 0 for k,j,e in rows]
        duration,_,_,events=replay(6000,96,plan)
        print("source ticks",duration)
        for lag in (0,100):
            compare(events,lag)
