"""One row per source block, including silent startup. Output to stdout as CSV.
Schedules are precomputed. Completion labels are read from the receiver replay.
"""
from csv import writer
from sys import stdout
from pause_recheck import check, contacts
from variable_check import replay


def timing(rows, transfer):
    d = [max(int(transfer),e[1]) if e else 0 for k,j,e in rows]
    n, counts, _, events = replay(6000,96,d)
    check(counts == [2999,3000] and n == 4*6000+sum(d))
    first = {k:(t,j,i) for t,k,j,i in events}
    check(len(first) == len(events) == 5999 and set(first) == set(range(1,6000)))
    raw = {}
    for t,k,j,i in events:
        u = t+100*i
        check((u,i) not in raw)
        raw[u,i] = k
    result = []
    matches = 0
    for k in range(6000):
        if k == 0:
            result.append(["","",""])
            continue
        t,j,i = first[k]
        event = rows[4*k+j][2]
        check(event is not None and event[0]==i)
        other = raw.get((t+100*i,1-i),"")
        if other != "":
            check(other != k)
            matches += 1
        result.append([t,t+100*i,other])
    check(matches == 2*(166 if transfer else 110))
    return result


if __name__ == "__main__":
    rows=list(contacts(6000,96))
    fast=timing(rows,False)
    service=timing(rows,True)
    w=writer(stdout,lineterminator="\n")
    w.writerow(["block","contact","arm","extra_until_full",
                "H12_corrected","H12_raw","H12_other_block_at_raw",
                "H13_plan_corrected","H13_plan_raw","H13_plan_other_block_at_raw"])
    for k in range(6000):
        events=[(j,e) for _,j,e in rows[4*k:4*k+4] if e]
        check(len(events)==int(k>0))
        data=["","",""]
        if events:
            j,e=events[0]
            data=["early" if j==2 else "late","AB"[e[0]],e[1]]
        w.writerow([k]+data+fast[k]+service[k])
