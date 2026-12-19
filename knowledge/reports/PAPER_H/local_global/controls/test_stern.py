"""Standardbibliothek. Exakte Tests zum Kontrast am mittleren Schnitt."""
from fractions import Fraction as F
from math import asin, sqrt, cos, sin, pi, prod
from itertools import permutations
import csv
from pathlib import Path

def mul(A,B):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]

def trans(A):
    return [list(row) for row in zip(*A)]

def det(A):
    return sum((-1)**sum(j>k for i,j in enumerate(s) for k in s[i+1:]) *
               prod(A[i][j] for i,j in enumerate(s)) for s in permutations(range(4)))

def diff(A,B):
    return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]

I=[[F(i==j) for j in range(4)] for i in range(4)]

def rotation(G,i):
    K=[[F(0)]*4 for _ in range(4)]
    K[i]=G[i+1][:]
    K[i+1]=[-x for x in G[i]]
    K2=mul(K,K)
    U=[[I[j][k]+8*K2[j][k]-4*(1-2*G[i][i+1])*K[j][k] for k in range(4)] for j in range(4)]
    assert mul(trans(U),mul(G,U))==G
    return U

def trial(p,q,m):
    assert 2<=p<q<m
    k=q-p
    rho=F(p-1,p)
    rhoq=F(q-1,q)
    b=rho/p
    l=b*F(k,q-1)
    lp=F((q-1)*(m-q),q*q*(m-1))
    mu=F(m-q,q*(m-1))
    assert mu==lp/rhoq
    # Geometrische Reihen über die gemeinsamen reinen Kanten
    assert rho*rho*(F(1,p-1)-F(1,q-1))==l
    so=b*rhoq*(1-F(p-1,q-1))/(1-F(1,q))
    sn=-b*rhoq*F(p,q-1)/(1-F(1,q))
    fo=b*rhoq*(F(1,q-1)-F(1,m-1))
    assert so==l and sn==-rho/(q-1) and fo==b*mu
    assert lp*so-fo==lp*sn
    assert p*so+k*sn==0
    assert sn*sn/(so*so)==F(p*p,k*k)
    # Nichtorthogonaler Simplex, Projektion auf den ganzen Kontrastraum
    norm2=k-k*F(k-1,q-1)
    assert rhoq*(p*so*so+k*sn*sn)==l*rho
    assert (k*sn)**2==norm2*l*rho
    assert so*norm2==k*sn*F(-k,q-1)
    assert sn*norm2==k*sn*(1-F(k-1,q-1))
    # Basis w,Dw,B,EB mit B = -Summe der neuen Vektoren, nicht normiert
    h=-k*sn
    G=[[1,l,h,mu*h],[l,l,h,mu*h],[h,h,norm2,mu*norm2],[mu*h,mu*h,mu*norm2,mu*norm2]]
    assert det(G)==l*(1-l)*mu*(1-mu)*norm2**2/p
    U=rotation(G,0)
    # Für den zweiten Block werden die Normquadrate in der Dyade herausdividiert
    H=[[v/norm2 for v in row] for row in G]
    T=rotation(H,2)
    V=mul(T,U)
    assert mul(trans(V),mul(G,V))==G and det(V)==1
    a=8*l*(1-l)
    ap=8*mu*(1-mu)
    S=a+ap-a*ap*rho/2
    P=a*ap/p
    assert S==(4-sum(V[j][j] for j in range(4)))/2
    assert P==det(diff(I,V))/4 and P>0 and S*S>4*P
    big=(float(S)+sqrt(float(S*S-4*P)))/2
    small=float(P)/big
    slow=2*asin(sqrt(small/2))
    fast=2*asin(sqrt(big/2))
    wf=(float(1-mul(G,V)[0][0])-small)/(big-small)
    assert 0<=wf<=1
    d=1-mul(G,V)[0][0]
    assert d==a+ap*rho*l*(5-20*l+16*l*l)
    assert d*(S-d)>P
    ws=(big-float(d))/(big-small)
    assert abs(1-ws-wf)<1e-12
    return slow,fast,wf,ws,float(l),float(mu)

def main():
    if not __debug__: raise RuntimeError('Assertions aktivieren')
    count=0
    for p in range(2,34):
        for k in {1,2,p-1,p,p+1,2*p,p*p}:
            for j in {1,2,k,p,2*p,p*p}:
                trial(p,p+k,p+k+j)
                count+=1
    print(count,'rationale Kontrollen der Kopplungsidentitäten sowie von Gram, Spur und Determinante')
    with Path(__file__).with_name('skalen.csv').open('w',newline='') as file:
        wr=csv.writer(file)
        wr.writerow(['p','q','m','alte_einzelkopplung','neue_einzelkopplung','gesamt','langsam','schnell','quotient_durch_Wurzel_p','prognose','schnelles_Gewicht','langsames_Gewicht','gewichteter_Quotient_durch_Wurzel_p'])
        for p in (2,4,16,64,256,4096,65536,1048576):
            for q,m in [(p+1,p+2),(p+2,p+3),(2*p,3*p),(2*p,4*p),(3*p,4*p),(2*p,2*p+1)]:
                s,f,w,z,l,mu=trial(p,q,m)
                ratio=sqrt(l/mu)+sqrt(mu/l)
                wr.writerow([p,q,m,l,l*(p/(q-p))**2,1-1/p,s,f,f/s/sqrt(p),ratio,w,z,f/s*sqrt(w*z/p)])
                if p>=65536:
                    assert abs(f/s/(ratio*sqrt(p))-1)<.0001
                    assert abs(f/s*sqrt(w*z/p)-1)<.0001
    # Bei der punktweisen Wahl eines einzelnen d=p wechselt der Status beim nächsten Fenster.
    print('Stetigkeitskontrolle fuer einen festen Weg je Fensterpaar, asymptotische Vorhersage',
          ((1+cos(2*sqrt(2)*pi))/2)**2,1)
if __name__=='__main__':
    main()
