"""Exact four-dimensional checks on alternating stars. No floating-point angles."""
from fractions import Fraction as F


def check(q, m, l):
    rho = F(q-1, q)
    u, v = F(m-q, q*(m-1)), F(l-m, m*(l-1))
    w = v*(1-v)
    A = rho**2/(1-u)
    # Coordinates on sqrt(1-u) H, sqrt(u) K, rho sqrt(u) c, rho sqrt(uw) t.
    def energy(x):
        a,b,c,d=x
        return (1-u)*a*a + u*b*b + rho*rho*u*(2*b*c+c*c+w*d*d)

    def cycle(x):
        a,b,c,d=x
        h,k = a,b+rho*rho*c
        for _ in range(2):
            h,k=(2*u-1)*h-2*u*k,2*(1-u)*h+(2*u-1)*k
        a,b=h,k-rho*rho*c
        z,t=c+b,d
        for _ in range(2):
            z,t=(2*v-1)*z-2*w*t,2*z+(2*v-1)*t
        return a,b,z-b,t

    x = rho/(1-u),F(),F(),F()
    reads = []
    for _ in range(17):
        if energy(x)!=A:
            raise ArithmeticError("Gram invariant")
        reads.append(1-A+rho*x[0])
        x = cycle(x)

    a,b,c,d=reads[1:5]
    m1=1-a
    m2=(b-1+4*m1)/2
    m3=(1-c-9*m1+12*m2)/4
    m4=(d-1+16*m1-40*m2+32*m3)/8
    det=m1*m3-m2*m2
    if not det>0:
        raise ArithmeticError("degeneracy")
    B=(m1*m4-m2*m3)/det
    C=(m2*m4-m3*m3)/det
    P,Q=8*u*(1-u),8*w
    if B!=P+Q-rho*rho*P*Q/2 or C!=(1-rho*rho)*P*Q:
        raise ArithmeticError("spectral coefficients")
    if not P*P-B*P+C<0<4-2*B+C:
        raise ArithmeticError("root placement")
    # Recover the stationary offset and predict every remaining sample.
    weight=(B*m1-m2)/C
    if weight!=A:
        raise ArithmeticError("stationary offset")
    y=[r-1+weight for r in reads]
    for i in range(len(y)-4):
        if y[i+4]-2*(2-B)*y[i+3]+(6-4*B+4*C)*y[i+2]-2*(2-B)*y[i+1]+y[i]:
            raise ArithmeticError("future read")
    return B,C


if __name__=="__main__":
    from itertools import combinations
    triples=list(combinations(range(2,16),3))
    for triple in triples:
        check(*triple)
    print(len(triples),"arity triples,",17*len(triples),"energy checks,",
          13*len(triples),"future signed reads")
