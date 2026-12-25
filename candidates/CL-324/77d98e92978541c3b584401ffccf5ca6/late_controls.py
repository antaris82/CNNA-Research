from fractions import Fraction as R
from controls import Q, coerce, floor, zero, one

a0=Q(R(0),R(3,28)); eta=R(81,337); p=R(1,4); half=R(1,2)
x,y=R(1),R(0)
tot=[zero,zero]; counts=[0,0]; checks=0; hits=[0,0]
for k in range(1024):
    c=x*x-7*y*y; s=Q(R(0),2*x*y)
    assert coerce(c*c)+s*s==one;checks+=1
    for i in range(2):
        sign=1 if i==0 else -1
        w=half*(one+sign*s)
        def profile(f):
            return coerce(R(k%2,2)+f/2)-sign*a0+sign*a0*c+sign*(f/2-p)*s
        pre=tot[i]+eta*w;post=tot[i]+w
        assert pre == coerce(k//2)+profile(eta)
        assert post == coerce(k//2)+profile(R(1))
        assert profile(R(1))-profile(eta)==(1-eta)*w
        checks+=3
        t=sign*s
        if k%2 and c>R(999,1000) and zero<t:
            e=profile(R(1))-1
            assert e==p*t-sign*a0*(1-c)
            assert R(1,8)*t<=e<=R(3,8)*t
            assert zero<e<coerce(R(1,20))
            assert zero<profile(eta)<one
            assert floor(pre)==k//2 and floor(post)==k//2+1
            assert post-floor(post)==e
            hits[i]+=1;checks+=6
        tot[i]=post;counts[i]=floor(post)
    x,y=-R(3,4)*x-R(7,4)*y,R(1,4)*x-R(3,4)*y
assert min(hits)>0
print(f'PASS {checks} exact controls across 1024 native rotation blocks including {hits} certified small late-start windows; numerical finite evidence only')
