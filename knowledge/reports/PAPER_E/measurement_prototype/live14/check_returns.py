"""Second recurrence check of the live trace. Finite comparison only."""
from csv import DictReader
from collections import Counter
from pathlib import Path
from decimal import Decimal as D,getcontext
if not __debug__:
    raise SystemExit("run without -O")
getcontext().prec=85
# From the signed pilot recurrence, u_t = h_t * 2^(t+1) / sqrt(7).
# Only the pilot arithmetic below is exact.
s,t=0,1
dates=[]
cost=0
for j in range(26081):
    val=7*s*t
    denom=1<<(2*j+3)
    if val>0:
        k=(denom+val-1)//val
        assert val >=7 and k<=(1<<(2*26081+1))//7+1
        if k>cost: cost,where=k,j
        dates.append(j)
    s,t=t,-4*s-3*t
assert len(dates)==6000 and dates[0]==4 and (cost,where)==(67999,5050)
assert set(y-x for x,y in zip(dates,dates[1:]))=={4,5}
print('minimum integer pilot gain and first worst slot', cost,where)
print('first slots',dates[:8], 'gap counts', sorted(Counter(y-x for x,y in zip(dates,dates[1:])).items()))
with (Path(__file__).resolve().parents[1]/'evidence'/'review14'/'trace.csv').open() as f:
    rows=list(DictReader(f))
assert len(rows)==len(dates)-1
# Double-angle recurrence for w_A - 1/2. Test the settled comparison
# directly, without calling the queue simulation or its contact code.
x,y=D(0),-(D(63).sqrt()/16)
A,B=D(0),D(0)
used=[]
margin=1
for i in range(6000):
    for j,dose in enumerate([D(81)/337,D(256)/337],2):
        a,b=A+(D('0.5')+x)*dose,B+(D('0.5')-x)*dose
        margin=min(margin,a%1,b%1,1-a%1,1-b%1)
        for arm,lo,hi in [('A',A,a),('B',B,b)]:
            if int(hi)>int(lo):
                record=rows[len(used)]
                assert int(record['rank'])==i and int(record['row'])==j and record['arm']==arm
                assert int(record['raw_slot'])==dates[i]
                tau=0
                lamp=min(1,(hi%1)*2)
                lamp=lamp*(2-lamp)
                while lamp<1:
                    tau+=1
                    assert tau<=7
                    lamp=1-(1-lamp)*max(0,1-2*lamp)**2
                for m,delay in [(1,0),(5,7)]:
                    moment=(dates[i]+1)*m
                    launch=moment+j+(j-2)*delay
                    receive=launch+(10 if arm=='A' else 110)
                    full=receive+(tau if delay else 0)
                    assert [int(record[k+str(m)]) for k in ('edge','injection','arrival','full')]==[moment,launch,receive,full]
                used.append(arm)
        A,B=a,b
    x,y=y,y/4-x
assert len(used)==5999 and margin>D('1e-5')
print('checked every trace row, closest integer distance',margin)
pairs=[(h,sum(x=='B' and y=='A' for x,y in zip(used,used[h:]))) for h in (100,752)]
assert pairs==[(100,42),(752,3)]
print(len(used),'full elements',sorted(Counter(used).items()),'ordered BA pairs',pairs)
