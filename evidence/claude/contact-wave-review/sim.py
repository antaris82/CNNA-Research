from fractions import Fraction as Q
import math
# y=ca+db, v=cb-2a, b'=cv (Wave.md); b hier in Einheiten von d*b, also v=cb-(7/16)a
c=Q(-3,4); tv=Q(-7,16)
def outU(a,b): return c*a+b
def outV(a,b): return tv*a+c*b
def run(sig,delay,n):
    x=[Q(0)]*delay+sig+[Q(0)]*n; f=s=Q(0); out=[]
    for t in range(n):
        a=x[t]; out.append(outU(a,f)); f,s=s,outV(a,f)*c
    return out
def sig(m):
    r=[]
    for k in range(m): r+= [Q((-1)**k),Q(0)]
    return r
A=run(sig(9),0,30); B=run(sig(9),1,31)
print([str(v) for v in A[:8]]); print('verzoegert = verschoben:',B[1:]==A and B[0]==0)
# Naeherung an -24/25
print(float(A[16]), float(Q(-24,25)))
def defect(b):
    e=sum(x*x for x in b); z=[0]+b+[0]; return sum((z[i+1]-z[i])**2 for i in range(len(z)-1))/e
for m in (5,20,80):
    print(m, defect([1.]*m), defect([math.sin(math.pi*(k+1)/(m+1)) for k in range(m)]), 4*math.sin(math.pi/(2*(m+1)))**2)
# Umlauf 2L, Antrieb Periode 4 (1,0,-1,0)
def far(Lp,T=400):
    q=[0.0]*(2*Lp); z=0
    for t in range(T):
        a=[1,0,-1,0][t%4]; f=q.pop(0); y=float(c)*a+f; q.append((float(tv)*a+float(c)*f)*float(c))
        if t%4==0: z=y
    return z
print([(l,round(far(l),6)) for l in range(1,7)])
