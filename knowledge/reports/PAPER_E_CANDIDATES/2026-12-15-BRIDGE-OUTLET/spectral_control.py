from fractions import Fraction as Q
from exact_control import params,step,inverse
import json

def inner(A,B,s2):
    x,a=A; y,b=B
    return x*y+s2*sum(v*b.get(j,0) for j,v in a.items())

def main():
    checks={'wandering_gram':0,'visible_correlation':0,'expansion_remainder':0}
    for p in range(2,13):
        c,s2,a=params(p)
        u=(Q(1),{}); e={0:(Q(0),{1:Q(1)})}
        for k in range(1,9):
            e[k]=step(*e[k-1],c,s2); e[-k]=inverse(*e[-k+1],c,s2)
        for i in range(-8,9):
            for j in range(-8,9):
                assert inner(e[i],e[j],s2)==(s2 if i==j else 0)
                checks['wandering_gram']+=1
        f=u; g=u; x=Q(0); bank={}
        for n in range(1,9):
            f=step(*f,c,s2);g=inverse(*g,c,s2)
            assert inner(u,f,s2)==inner(u,g,s2)==a**n
            checks['visible_correlation']+=2
            coef=2*c*a**(n-1)
            x+=coef*e[-n][0]
            for j,v in e[-n][1].items(): bank[j]=bank.get(j,Q(0))+coef*v
            assert x+a**n*g[0]==1
            assert all(bank.get(j,0)+a**n*g[1].get(j,0)==0 for j in set(bank)|set(g[1]))
            checks['expansion_remainder']+=1
    print(json.dumps(checks,indent=2))
if __name__=='__main__':main()
