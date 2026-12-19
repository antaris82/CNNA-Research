"""Direkter Test: dieselbe Marke ist im ersten Fenster neu, im zweiten alt."""
from math import sqrt,sin,cos,pi,asin
import numpy as np
def return_read(p,d,n):
    l=(p-1)/p**3
    lp=p/(p+1)**3
    s=l if d<p else -(p-1)/p**2
    f=(p-1)/p**2/(p+1)**2 if d<p else 0
    alpha=s/sqrt(l)
    beta=(lp*s-f)/sqrt(lp*(1-lp)*(1-l))
    r,x,t,v=np.eye(4)
    B=r*alpha+t*sqrt(1-alpha**2)
    Y=x*beta+v*sqrt(1-beta**2)
    w=r*sqrt(l)+x*sqrt(1-l)
    def U(a,b,l):
        j=np.outer(b,a)-np.outer(a,b)
        th=4*asin(sqrt(l))
        return np.eye(4)-sin(th)*j+(1-cos(th))*j@j
    V=U(B,Y,lp)@U(r,x,l)
    return (w@np.linalg.matrix_power(V,n)@w)**2

if __name__=='__main__':
    print('p, Marke, Runden, erstes Fenster, verschobenes Fenster')
    for p in (4,32,256,2048,16384,131072,1048576):
        n=int(pi*p/2)
        r=return_read(p,p,n)
        t=return_read(p+1,p,n)
        print(p,p,n,format(r,'.10g'),format(t,'.10g'),sep=', ')
    assert abs(r-((1+cos(2*sqrt(2)*pi))/2)**2)<1e-5 and abs(t-1)<1e-5
