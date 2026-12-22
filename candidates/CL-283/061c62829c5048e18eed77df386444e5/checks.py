from fractions import Fraction as Q
from random import Random

rng = Random(283)
count = 0
def check(p):
    global count
    assert p
    count += 1
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(a,x): return tuple(a*z for z in x)
def sub(x,y): return add(x,scale(-1,y))
def norm(x): return sum(z*z for z in x)
def mul(x,y): return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
def conj(x): return x[0],-x[1]
zero = (Q(0),Q(0))
a, beta = Q(11753,15625),Q(-10296,15625) # native P=5 comparison
check(a*a+beta*beta == 1)
def collision(u,x,w):
    return mul(u,sub(scale(a,x),scale(beta,w))),add(scale(beta,x),scale(a,w))
def undo(u,x,y):
    z=mul(conj(u),x)
    return add(scale(a,z),scale(beta,y)),sub(scale(a,y),scale(beta,z))
def score(z,d):
    return (z[0]+(-1 if d else 1)*z[1])**2/2
for u in [(Q(1),Q(0)),(Q(0),Q(1)),(Q(3,5),Q(4,5)),(a,beta)]:
    for trial in range(20):
        pair=lambda: tuple(Q(rng.randint(-5,5),rng.randint(1,6)) for _ in range(2))
        x=pair(); inlet=[pair() for _ in range(12)]; old=[pair() for _ in range(3)]
        tape=old[:]; bank=x; taken=0; scores=[0,0]
        history=[bank]
        for w in inlet:
            v,y=collision(u,bank,w)
            check(undo(u,v,y)==(bank,w))
            check(norm(bank)+norm(w)==norm(v)+norm(y))
            check(score(y,False)+score(y,True)==norm(y))
            taken+=norm(w); tape.insert(0,y)
            bank=v; history.append(bank)
            for d in (False,True): scores[d]+=score(y,d)
            n=len(history)-1
            check(all(sum(score(z,d) for z in tape[:n])==scores[d] for d in (False,True)))
            check(norm(bank)+sum(scores)==norm(x)+taken)
            check(tape[n:]==old)
            for m in range(len(old)+1):
                for d in (False,True):
                    check(sum(score(z,d) for z in tape[:n+m])==
                          scores[d]+sum(score(z,d) for z in old[:m]))
        padded=[zero,zero]+old
        for M in range(len(old)+1):
            check(sum(map(norm,padded[:M+2]))==sum(map(norm,old[:M])))
            for L in range(len(inlet)+1):
                check(sum(map(norm,inlet[L:]))+sum(map(norm,padded[M+2:]))==
                      sum(map(norm,inlet[L:]))+sum(map(norm,old[M:])))
        for L in range(len(inlet)+1):
            bank1=bank2=x; diffEnergy=0; tailEnergy=0
            s1=[0,0]; s2=[0,0]
            for n,w in enumerate(inlet):
                bank1,y1=collision(u,bank1,w)
                bank2,y2=collision(u,bank2,w if n<L else zero)
                diffEnergy+=norm(sub(y1,y2))
                if n>=L: tailEnergy+=norm(w)
                check(norm(sub(bank1,bank2))+diffEnergy==tailEnergy)
                for d in (False,True):
                    s1[d]+=score(y1,d); s2[d]+=score(y2,d)
                    cap=norm(x)+sum(map(norm,inlet))
                    check((s1[d]-s2[d])**2<=4*cap*tailEnergy)
print("EXACT_RATIONAL_PASS",count)
