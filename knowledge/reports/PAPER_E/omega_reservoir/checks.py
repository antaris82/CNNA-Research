from fractions import Fraction as F
from itertools import product
from collections import Counter

count = Counter()

def verify(name, test):
    if not test:
        raise ArithmeticError(name)
    count[name] += 1

def rotation(z, a):
    x,y = z
    c,s = (1-a*a)/(1+a*a),2*a/(1+a*a)
    return c*x-s*y, s*x+c*y

unit = (F(1),F(0))
for a in (F(i,16) for i in range(-48,49)):
    emit = (-F(3,4)*a-F(7,16))**2
    left = F(7,16)*(a-F(3,4))**2
    extra = emit - F(49,256) - a*a
    verify('port balance', emit+left == F(7,16)+a*a)
    verify('port matched', extra == F(63,256)-left)
    off, on, reserve_off, reserve_on = F(49,256),emit,F(63,256),left
    for j in range(25):
        verify('afterglow', on-off-a*a == extra*F(9,16)**j)
        off,on = off+F(7,16)*reserve_off,on+F(7,16)*reserve_on
        reserve_off,reserve_on = F(9,16)*reserve_off,F(9,16)*reserve_on

for den in (8,12,16,24,32):
    x = F(1,den**2)
    y = 1-x
    g = 1-x*y
    for t in [F(i,32) for i in range(-64,65)]+[-x/g,-x]:
        j = x*t*t+x*(1-y*t)**2
        surplus = j-x-t*t
        verify('cross term', j-(x*t*t+x+x*(y*t)**2) == -2*x*y*t)
        verify('optimum', g*surplus+y*(g*t+x)**2 == y*x*x)
        if t == -x:
            verify('early surplus',surplus == x*x*y*(1+x*y)>0)

for k in range(9):
    n=2**k
    z=unit
    budget=moment=F(0)
    for j in range(n):
        a=F(n,n*n+j*(j+1))
        z=rotation(z,a)
        budget += a*a
        moment += j*a*a
        verify('dyadic path',z==rotation(unit,F(j+1,n)))
    verify('complete', z==(0,1) and budget<=F(1,n) and (k==0 or F(1,16)<=moment<=1))

z=unit
joint=F(0)
for k in range(4):
    initial=z
    parts=[]
    for i in range(2**k):
        block=2**k-1+i
        n=2**block
        d=n-1
        for j in range(n):
            num=i*n+j
            den=2**k*n
            a=F(den,den*den+num*(num+1))
            z=rotation(z,a)
            parts.append((d+j+1)*a*a)
        verify('sparse path',z==rotation(initial,F(i+1,2**k)))
    while len(parts)>1:
        parts=[sum(parts[i:i+2]) for i in range(0,len(parts),2)]
    group=parts[0]
    joint+=group
    verify('sparse tail',group<=F(2,2**k) and joint<=4)
    verify('same prefix and frozen cut',z==(-initial[1],initial[0]) and z[1]**2!=initial[1]**2)

full=0
for n in range(6):
    for series in product((F(-1),F(-1,2),F(0),F(1,2),F(1)), repeat=n):
        z=unit
        for a in series:
            z=rotation(z,a)
        e=sum(a*a for a in series)
        g=(1-z[0])**2+z[1]**2
        verify('duration', g<=4*n*e)
        full+=int(z[1]**2==1)
        for d in (0,1,7,100):
            price=sum((d+1+i)**2*a*a for i,a in enumerate(series))
            verify('second moment',(d+1)*g+F((d+1)**2,d+n+1)*g<=8*price)

for alpha,beta in ((F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(7,25),F(24,25))):
    for pilot in (F(0),F(1),F(-2),F(10)):
        for stream in ((F(0),)*8,(F(1),)+(F(0),)*7,
                       (F(1,10),)+(F(0),)*7,
                       tuple(F(i%5-2,3) for i in range(32))):
            load,bank,record=F(3),F(0),F(0)
            total=load**2
            tape=[]
            for t in stream:
                initial=(load,bank,record,t)
                load,bank=rotation((load,bank),pilot*t)
                drive,record=alpha*bank-beta*record,beta*bank+alpha*record
                bank,output=alpha*drive-beta*t,beta*drive+alpha*t
                tape=[output]+tape
                total+=t*t
                verify('live balance',load**2+bank**2+record**2+sum(a*a for a in tape)==total)
                drive0,t0=alpha*bank+beta*output,-beta*bank+alpha*output
                bank0,record0=alpha*drive0+beta*record,-beta*drive0+alpha*record
                verify('live inverse',(*rotation((load,bank0),-pilot*t),record0,t0)==initial)
            if all(t==0 for t in stream):
                verify('silent stock',load==3 and sum(a*a for a in tape)==0)
            if pilot*stream[0]==1 and all(t==0 for t in stream[1:]):
                verify('empty after trigger',load==0)
print('exact rational identities and inequalities',sum(count.values()))
print(dict(count))
print('complete transfers among',count['duration'],'finite test trains:',full)
