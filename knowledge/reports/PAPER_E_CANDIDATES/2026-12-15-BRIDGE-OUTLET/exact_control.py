from fractions import Fraction as Q
from math import asin, sqrt, cos, pi, floor, exp, log1p
import json

def params(p):
    l=Q(p-1,p**3); c=2*l-1; s2=4*l*(1-l); a=1-2*s2
    assert c*c+s2==1
    return c,s2,a

def rotate(x,y,c,s2):
    t=x+c*y
    return x-2*s2*t, -y+2*c*t

def step(x,bank,c,s2):
    z=dict(bank); x,z[0]=rotate(x,z.get(0,Q(0)),c,s2)
    return x,{j+1:v for j,v in z.items() if v}

def inverse(x,bank,c,s2):
    z={j-1:v for j,v in bank.items()}; y=z.get(0,Q(0)); a=1-2*s2
    x,z[0]=a*x+2*c*s2*y,-2*c*x+a*y
    return x,{j:v for j,v in z.items() if v}

def energy(x,bank,s2): return x*x+s2*sum(v*v for v in bank.values())

def main():
    checks=dict(rotation=0,inverse=0,orbit=0,ledger=0,return_obstruction=0,incoming=0)
    for p in range(2,31):
        c,s2,a=params(p); b2=4*c*c*s2
        assert a*a+b2==1 and b2>0
        for i in range(-3,4):
            for j in range(-3,4):
                x,y=Q(i,3),Q(j,5)
                u,v=rotate(x,y,c,s2)
                assert (u,v)==(a*x-2*c*s2*y,2*c*x+a*y)
                assert x*x+s2*y*y==u*u+s2*v*v
                checks['rotation']+=1
                bank={-2:Q(2,7),-1:Q(-1,5),0:y,2:Q(3,8)}
                bank={k:v for k,v in bank.items() if v}
                xx,bb=step(x,bank,c,s2)
                assert inverse(xx,bb,c,s2)==(x,bank)
                assert energy(xx,bb,s2)==energy(x,bank,s2)
                checks['inverse']+=1
        for x0 in [Q(-3,5),Q(0),Q(1),Q(4,3)]:
            x,bank=x0,{}
            for n in range(1,21):
                x,bank=step(x,bank,c,s2)
                expect={k:2*c*a**(n-k)*x0 for k in range(1,n+1)}
                assert bank=={k:v for k,v in expect.items() if v}
                assert x==a**n*x0
                checks['orbit']+=1
                assert energy(x,bank,s2)==x0*x0
                assert s2*sum(v*v for v in bank.values())==(1-a**(2*n))*x0*x0
                checks['ledger']+=1
        u,v=rotate(Q(1),Q(0),c,s2); w,_=rotate(u,v,c,s2)
        assert w-a*a==-b2
        checks['return_obstruction']+=1
        x,bank=step(Q(0),{0:Q(1)},c,s2)
        assert x==-2*c*s2!=0
        checks['incoming']+=1
    diagnostics=[]
    for p in [100,101,102,1000,1001,1002,10000,10001,10002]:
        c,s2,a=params(p); t=pi/6; theta=4*asin(sqrt(float(Q(p-1,p**3))))
        N=floor(t*p*p)
        diagnostics.append(dict(p=p,final_read_energy=cos(N*theta)**2,compressed_energy=exp(2*N*log1p(-2*float(s2))),target=exp(-16*t)))
    print(json.dumps({'exact_checks':checks,'diagnostics_not_proofs':diagnostics},indent=2))
if __name__=='__main__':main()
