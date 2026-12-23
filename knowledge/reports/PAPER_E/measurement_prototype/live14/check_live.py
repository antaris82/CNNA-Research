"""One causal pass. Reference records are opened only after the two runs."""
from collections import deque, Counter
import csv
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from math import isqrt
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'numerics'))
from settled import Arm, ceil, require

def doses(x,y,den,scale,h):
    # q = ((x + y sqrt(7)), (-x + y sqrt(7))) / den
    # q_A^2 / 2 and q_B^2 / 2 = 1/2 +/- xy sqrt(7) / den^2
    require(x*x+7*y*y == den*den)
    res=[]
    for i,xy in enumerate((x*y,-x*y)):
        low,high=sorted((xy*h,xy*(h+1)))
        half=scale*den*den//2
        require(0 < half+low <= half+high < 2*half)
        res.append(tuple(((half+low)*u//(337*den*den),ceil((half+high)*u,337*den*den))
                         for u in (81,256)))
    return res

def run(n,b,ks,g,path,bits):
    """Integer enclosure of the matched oscillator, two finite rails, two arms and H12."""
    m=1+(b+1)//2
    stock=sum(path)+m*(n+4)+m-1
    d=1<<bits
    h=isqrt(7*d*d)
    control=(1,0,1)
    rotor=(1,0,1)
    gates=deque([control]+[None]*(m-1))
    rails=[deque([None]*j) for j in (2,3+b)]
    propagation=[deque([None]*a) for a in path]
    arms=[Arm(Q(g),2,d) for _ in path]
    last=[None,None]
    emitted=[]
    contacts=[]
    completed=[]
    inputs=0
    flight=0
    surplus=0
    pilot=0
    nearest=d
    deadlines={}
    for t in range(stock):
        state=gates.pop()
        packet=None
        if state is not None and pilot<n:
            x,y,c=state
            state=(-3*x-7*y,x-3*y,4*c)
            z=state[1]
            if (y<0 and z<0) or (y>0 and z>0):
                # K_s s_t >= 1. No control sign or rank is read from a table.
                if 7*ks*y*z < 4*c*c:
                    raise ValueError(('pilot partial',pilot,t+1))
                v,w,den=rotor
                q=doses(v,w,den,d,h)
                packet=(len(emitted),q)
                rotor=(-3*v-7*w,v-3*w,4*den)
                if emitted:
                    for i,length in enumerate(path):
                        deadlines[(i,t+length)]=len(emitted)-1
                emitted.append((pilot,t+1))
                inputs+=4096
                surplus+=1063
            pilot+=1
        gates.appendleft(state)
        a,c=[line.pop() for line in rails]
        require(a is None or c is None)
        for line in rails:
            line.appendleft(packet)
        active=a if a is not None else c
        row=int(c is not None)
        if active is not None:
            block,parts=active
            flight+=(729,2304)[row]
            contacts.append((t+1,block,row))
            require(t+1==emitted[block][1]+(2,3+b)[row])
        for i,arm in enumerate(arms):
            propagation[i].append(active and (block,row,parts[i][row]))
            received=propagation[i].popleft()
            if received is None:
                low=high=0
            else:
                k,j,(low,high)=received
                last[i]=(k,j,t+1)
            old=arm.count
            arm.advance(low,high)
            if (i,t+1) in deadlines and arm.pending:
                raise ValueError(('pending at checkpoint',deadlines[(i,t+1)],'AB'[i],t+1))
            if received is not None:
                require(arm.lo//d==arm.hi//d)
                nearest=min(nearest,arm.lo%d)
            if old!=arm.count:
                k,j,t0=last[i]
                require(old+1==arm.count)
                completed.append((k,i,j,t0,t+1))
        require(inputs==surplus+flight+729*sum(x is not None for x in rails[0])
                                  +2304*sum(x is not None for x in rails[1]))
    completed.sort()
    require(pilot==n and len(contacts)==2*len(emitted))
    require(all(x is None for r in rails+propagation for x in r))
    require(all(not x.pending for x in arms))
    require(all(x[0]==k for k,x in enumerate(completed,1)))
    require(len(completed)+1==len(emitted))
    require(all(a==emitted[k][1]+(2,3+b)[j]+path[i] and a<=z<=a+b for k,i,j,a,z in completed))
    return (emitted,contacts,completed,stock,ceil(d,nearest),[x.count for x in arms])

def trial(n,b,K,g,path):
    x=run(n,b,K,g,path,96)
    y=run(n,b,K,g,path,192)
    require(x==y)
    return x

def verify():
    N=26081
    path=(10,110)
    a=trial(N,7,67999,2,path)
    b=trial(N,0,67999,100000,path)
    require(len(a[0])==len(b[0])==6000)
    require([j for j,t in a[0]]==[j for j,t in b[0]])
    require([t for j,t in a[0]]==[5*t for j,t in b[0]])
    require([v[:3] for v in a[2]]==[v[:3] for v in b[2]])
    for r in (a,b):
        require(r[5]==[2999,3000])
    # Full check against the older, separately initialized run. Its epoch is 24 ticks later on this clock.
    old=list(csv.DictReader((root/'evidence'/'review13'/'trace.csv').open()))
    output=StringIO()
    w=csv.writer(output,lineterminator='\n')
    w.writerow(['rank','raw_slot','arm','row','edge5','injection5','arrival5','full5',
                'edge1','injection1','arrival1','full1'])
    for j,(prev,(k,i,r,u,t),(_,_,_,v,z)) in enumerate(zip(old,a[2],b[2],strict=True),1):
        p,s=a[0][k]
        require(k==j==int(prev['block']) and 'AB'[i]==prev['arm'])
        require(p==int(prev['pilot_slot']) and s==int(prev['edge']))
        require(4*k+2+r==int(prev['row']) and int(prev['detector_tick'])+24==t)
        require(t-u==int(prev['age_at_completion']) and v==z)
        w.writerow([k,p,'AB'[i],2+r,s,u-path[i],u,t,p+1,v-path[i],v,z])
    try:
        run(N,0,67998,100000,path,96)
    except ValueError as err:
        require(err.args[0][0]=='pilot partial')
        rejected=err.args[0]
    else:
        raise ArithmeticError('lower pilot gain unexpectedly passed')
    slow=[]
    for bits in (96,192):
        try:
            run(128,0,67999,2,path,bits)
        except ValueError as err:
            require(err.args[0][0]=='pending at checkpoint')
            slow.append(err.args[0])
    require(len(slow)==2 and slow[0]==slow[1])
    return a,b,output.getvalue().encode(),rejected,slow[0]

if __name__=='__main__':
    a,b,data,neg,slow=verify()
    if sys.argv[1:]==['--trace']:
        sys.stdout.buffer.write(data)
    elif not sys.argv[1:]:
        for m,r in [(5,a),(1,b)]:
            tags=[t for t,k,j in r[1] if j==0]
            print('divider',m,'ready per arm',r[3],'first edges',r[0][:3],'first early arrivals at origin',tags[:3])
            print('records A/B',r[5],'delayed',sum(t>u for k,i,j,u,t in r[2]),'last completion',max(c[4] for c in r[2]))
            print('sufficient normalized receiver gain for immediate saturation on these rows',r[4])
            for lag in (1,100,752):
                print('lag',lag,'tag gaps',dict(sorted(Counter(t-s for t,s in zip(tags[lag:],tags)).items())))
        print('pilot 67998 rejected',neg)
        print('divider 1 with g=2',slow)
        print('96/192 bits match, 5999 records cross-checked, CSV sha256',sha256(data).hexdigest())
    else:
        raise SystemExit('usage: check_live.py [--trace]')
