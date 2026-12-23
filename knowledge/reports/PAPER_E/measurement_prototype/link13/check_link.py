"""Finite H16 controls. All times are ticks except the final conditional SI example."""
from collections import Counter
import csv
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import math
import sys
from contextlib import redirect_stdout
from io import StringIO

root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'numerics'))
from variable_check import replay

if not __debug__:
    raise RuntimeError("Run without -O")


def source(count):
    # Multiplication on (x + sqrt(7) i y)/4^t. In particular no inverse angle is needed.
    x,y,t = 1,0,0
    positions = []
    gain = 0
    while len(positions) < count:
        a,b = -3*x-7*y,x-3*y
        if t < 200:
            assert x*x+7*y*y == 1<<(4*t)
            assert x*b-y*a == x*x+7*y*y
            assert -3*x+7*(-y) == a and -x-3*(-y) == -b
            assert (b*b - x*x - 9*y*y) == -6*x*y
            # The next turn can distinguish x,y from x,-y at fixed orientation.
            assert ((x+3*y)**2 == b*b) == (x*y == 0)
        if (y>0 and b>0) or (y<0 and b<0):
            positions.append(t)
            v = 7*y*b
            gain = max(gain, -(-(1<<(4*t+2))//v))
        x,y,t = a,b,t+1
    assert positions[:3] == [4,8,13]
    return positions,gain


def echo(d,sign):
    pos,vel,amp = 0,sign,1
    times = []
    for t in range(1,4*d+5):
        if pos == sign*d:
            amp = amp if vel == 1 else -amp
            vel = -vel
        pos += vel
        if pos == 0:
            assert vel == -sign and abs(amp)==1
            times.append(t)
    assert times == [2*d]
    return times[0]


def check():
    n,E = 6000,7
    dates,K = source(n)
    assert (dates[-1]+1,K)==(26081,67999)
    print("blocks",n,"pilot budget",dates[-1]+1,"minimum integer gain",K)
    for h in range(101):
        m = 1+(h+1)//2
        assert 4*(m-1) < 4+2*h <= 4*m
    D = 1+(E+1)//2
    pads,tag,starts = [],[],[]
    time = 0
    for k,j in enumerate(dates):
        gap = dates[k+1]-j if k+1<n else 4
        assert gap in (4,5)
        bonus = gap*D - (4+2*E)
        assert bonus >= 0
        starts.append(time)
        tag.append(time+3)
        assert time == D*(j-dates[0])
        pads.extend([0,0,E,E+bonus])
        time += gap*D
    print("minimum divider",D,"total ticks incl. four-turn terminal fill",time)
    for lag in (1,100,752):
        spans = Counter(tag[k+lag]-tag[k] for k in range(n-lag))
        assert set(spans)=={1:{20,25},100:{2170,2175},752:{16340,16345}}[lag]
        print("lag",lag,"tag spans",dict(sorted(spans.items())))
    first = replay(n,96,pads)
    second = replay(n,192,pads)
    assert first == second and first[0]==time and first[1]==[2999,3000]
    print("directed H12 replay 96/192 bits agrees. complete A,B",first[1])
    runs = first[3]
    assert [r[1] for r in runs] == list(range(1,n))
    old = list(csv.DictReader((root/'evidence'/'completions_9.csv').open()))
    examples = StringIO()
    out = csv.writer(examples,lineterminator='\n')
    out.writerow(['block','pilot_slot','edge','monitor_tag','arm','row','echo','age_at_completion','detector_tick','backdated','block_origin'])
    delayed = 0
    supports = {1:set(),100:set(),752:set()}
    for lag in supports:
        supports[lag].update(runs[k+lag][0]-runs[k][0] for k in range(len(runs)-lag))
        assert len(supports[lag])>2
        print("lag",lag,"completion spans",len(supports[lag]),"range",min(supports[lag]),max(supports[lag]))
    for d in range(1,101):
        for sign in (-1,1):
            echo(d,sign)
    for (a,b) in [(60,60),(10,110)]:
        echoes = [echo(a,-1),echo(b,1)]
        for t,k,j,i in runs:
            e = echoes[i]
            offset = 3 if j==2 else 4+E
            delta = t-starts[k]-offset
            assert (j,i,delta) == (2 if old[k]['contact']=='early' else 3,'AB'.index(old[k]['arm']),int(old[k]['extra_until_full']))
            assert 0<=delta<=E
            clock = t + (a,b)[i]
            delayed += (delta>0 and a==b)
            corrected = clock - e//2 - delta
            origin = corrected-offset
            assert corrected == starts[k]+offset
            assert origin + D*(dates[0]+1) == D*(dates[k]+1)
            assert (clock - e//2 == corrected) == (delta==0)
            if a!=b:
                out.writerow([k,dates[k],D*(dates[k]+1),tag[k],'AB'[i],4*k+j,e,delta,clock,corrected,origin])
    print("flight-only dates wrong at first completion",delayed,"of",len(runs))
    print("moved-route trace sha256",sha256(examples.getvalue().encode()).hexdigest())
    # One optional identification for a falsification test. SI values are external.
    c = 299792458
    carrier = Q(c*10**9,1550)
    ratio = (1-math.acos(.75)/math.pi)/2
    tau = ratio/float(carrier)
    print("hypothetical principal branch for 1550 nm, fs per turn",format(1e15*tau,'.6f'))
    print("cycles per optical turn",format(ratio,'.9f'),"triangle",format(math.sqrt(7)/8,'.9f'))
    assert abs(ratio-math.sqrt(7)/8)>.05
    return examples.getvalue()


if __name__=='__main__':
    if len(sys.argv)>1:
        if sys.argv[1:]!=['--trace']: raise SystemExit('usage: check_link.py [--trace]')
        with redirect_stdout(StringIO()): data=check()
        sys.stdout.buffer.write(data.encode())
    else: check()
