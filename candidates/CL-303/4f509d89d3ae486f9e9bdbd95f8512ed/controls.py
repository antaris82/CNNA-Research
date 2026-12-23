from fractions import Fraction as Q
from itertools import product

# The original single phase rotor has numerator (-3x-7y,x-3y)
# and denominator four; use exact integer coefficients of Q(sqrt(7)).
z=[(1,0,1)]
for i in range(1027):
    x,y,d=z[-1]; z.append((-3*x-7*y,x-3*y,4*d))
count=0
for k in range(2,1026):
    x,y,d=z[k]; den=z[k+2][2]**2
    T=-(x*x-7*y*y)*(den//(d*d))
    def D(i):
        x,y,d=z[i]; return 4*x*y*(den//(d*d))
    for gaps in product((20,25),repeat=4):
        ts=[0]
        for gap in gaps:ts.append(ts[-1]+gap)
        w1=ts[3]-ts[1];w2=ts[4]-ts[0]
        # arbitrary affine drift in the common contrast coordinate
        def read(i,j):return D(i)+(19-3*ts[j])*den
        d1=read(k+1,3)-read(k-1,1)
        d2=read(k+2,4)-read(k-2,0)
        assert 8*(w2*d1-w1*d2)==(12*w2-3*w1)*T
        assert 4*w2>w1>0
        count+=1
print("exact unequal-time affine drift identity",count)
# Calibrated signed rows, full norm, lag and intensity alias.
cases=0
for c,a,b in product([Q(-3,4),Q(-1,2),Q(0),Q(2,3)],[Q(i,3) for i in range(-6,7)],[Q(i,5) for i in range(-6,7)]):
    u=(-c*a,c*b);v=(c**3*a,-c**3*b)
    A=2*(u[0]**2+v[0]**2);B=2*(u[1]**2+v[1]**2)
    T=2*(u[0]*u[1]+v[0]*v[1]);G=2*c*c*(1+c**4)
    assert (A,B,T)==(G*a*a,G*b*b,-G*a*b)
    assert T*T==A*B
    assert u[0]*v[1]==u[1]*v[0]
    assert (1+c**4)*(u[0]*v[1]+u[1]*v[0])==-c*c*T
    assert (u[0]**2,u[1]**2,v[0]**2,v[1]**2)==(u[0]**2,(-u[1])**2,v[0]**2,(-v[1])**2)
    cases+=1
print("signed/readout rational controls",cases)
cases=0
for n,m,h,g in product(range(8),range(1,9),[Q(1,3),Q(1),Q(5,7)],[Q(1,3),Q(1),Q(5,2)]):
    stamp=lambda x:(g*h*x,h*x/g)
    I=lambda x,y:(y[0]-x[0])*(y[1]-x[1])
    vals={I(stamp(n+i),stamp(n+m+j)) for i,j in product(range(2),repeat=2)}
    assert vals=={h*h*(m-1)**2,h*h*m*m,h*h*(m+1)**2}
    cases+=1
print("exact unlabelled timestamp interval controls",cases)
