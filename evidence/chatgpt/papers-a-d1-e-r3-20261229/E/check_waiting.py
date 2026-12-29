"""Finite tests of D.3. No empirical data. Requires only the Python standard library."""
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext

def require(test):
    if not test:
        raise ArithmeticError('failed D.3 control')

def renewal():
    count = 0
    for g in [Q(1), Q(5, 4), Q(2), Q(9)]:
        for k in [Q(101, 100), Q(3, 2), Q(2), Q(4), Q(10)]:
            l = 1+2*k
            values = {Q(i, 128) for i in range(1,129)}
            for m in range(1,5):
                for b in [1/(2*g*l**m), l/((k-1)*l**m)]:
                    for s in [Q(999,1000),Q(1),Q(1001,1000)]:
                        if s*b <= 1:
                            values.add(s*b)
            last = [Q(0)]*5
            for v in sorted(values):
                x = x0 = 1-max(0, 1-g*v)**2
                for m in range(5):
                    require(v <= x <= 1 and x >= last[m])
                    last[m] = x
                    require(l**m*x0*(1-x) <= x <= 2*g*l**m*v)
                    require(x == 1 or (k-1)*l**m*v < l)
                    count += 1
                    if m < 4:
                        z=k*x
                        y=1-(1-x)*max(0,1-z)**2
                        if z < 1:
                            require(y==l*x*(1-z)**2+z*z*(3-2*z))
                        require((y==1)==(z>=1))
                        x=y
    print('Exact rational cell states including comparison boundaries:',count)
    require(1-(1-Q(1,2))**2==Q(3,4))
    require(1-(1-Q(3,4))*(1-Q(3,4))**2<1)
    print('Control for excluded renewal gain 1: a nonsaturated cell stays partial.')

def benchmark(precision, n=1000000):
    with localcontext() as c:
        c.prec=precision
        root=D(7).sqrt()
        a,b=D(1),D(0)
        ca,sa=D(1)/8,3*root/8
        eta=D(81)/337
        maxwait=0
        h12=h13=0
        tails=[[0]*9 for _ in range(4)]
        counts=[0,0]
        record=[]
        best=None
        returns=[]
        for k in range(n):
            final=[]
            for arm,sign in enumerate([1,-1]):
                base=D(k)/2+sign*((3*a+root*b)/4-D(3)/4)/root
                w=(1-sign*b)/2
                early=base+eta*w
                end=base+w
                final.append((end,early))
                for part,t in enumerate((early,end)):
                    require(abs(t-t.to_integral_value())>D('1e-22'))
                    if int(t)==counts[arm]:
                        continue
                    require(int(t)==counts[arm]+1)
                    counts[arm]+=1
                    v=t-int(t)
                    x=1-max(0,1-2*v)**2
                    permission=x
                    threshold=0
                    while 2*permission<1:
                        permission+=4*permission*(1-permission)**2
                        threshold+=1
                        require(threshold<=20)
                    wait=0
                    while x<1:
                        require(abs(2*x-1)>D('1e-22'))
                        require(5**wait*v<5 and wait<20)
                        x=1-(1-x)*max(0,1-2*x)**2
                        wait+=1
                    require(4*5**wait*v>=1)
                    require(max(1,wait)==threshold+1)
                    if k<6000:
                        h12+=wait
                        h13+=threshold+1
                    maxwait=max(maxwait,max(1,wait))
                    for m in range(min(9,max(1,wait))):
                        tails[2*arm+part][m]+=1
            require(sum(counts)==k)
            a,b=ca*a-sa*b,sa*a+ca*b
            if (k+1)%2==0:
                if best is None or a>best[0]:
                    best=a,(k+1)//2,final
            if k+1 in [100,1000,10000,100000,1000000]:
                record.append((k+1,maxwait))
                j=best[1]
                cap=D(4)/((k+1)//2)
                step=min(t-e for t,e in best[2])
                err=min(cap,step/2)
                if k+1>=1000:
                    require(all(t<j+err and e+err<=t for t,e in best[2]))
                    require(any(e<j<t<j+err for t,e in best[2]))
                    returns.append((k+1,j))
        require((h12,h13)==(9568,10384))
        return counts,record,returns,tails

if __name__=='__main__':
    renewal()
    c,r,e,t=benchmark(45)
    require((c,r,e,t)==benchmark(70))
    print('Decimal precision 45 and 70 agree on the following finite outputs. Gains g=kappa=2.')
    print('First 6000 blocks: H12 9568 extra ticks, H13 10384 extra ticks.')
    print('Counts A,B:',c)
    print('Prefix, largest H13 extra wait:',r)
    print('Prefix, largest number of renewals until the permission condition:',[(n,v-1) for n,v in r])
    print('Near-even test uses epsilon = min(4/J, half the smaller actual late increment).')
    print('Near-even return witnesses (N,j), block k=2j-1:',e)
    for name,row in zip(('A early','A late','B early','B late'),t):
        print(name,'number waiting >m ticks over 1000000 blocks for m=0..8:',row)
    print('These checks test finite prefixes only.')
