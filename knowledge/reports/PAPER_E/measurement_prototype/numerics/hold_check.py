"""First permitted local release on dyadic intervals. Supply counted per arm."""
from fractions import Fraction
from math import isqrt
from settled import Arm, ceil, require

def serve(arm, lo, hi):
    require(not arm.pending)
    before = arm.starts
    arm.advance(lo, hi)
    if arm.starts == before:
        require(not arm.pending)
        return 0
    # A saturated fresh cell also gets the final transfer into the stored span.
    for d in range(1, 200):
        arm.advance(0, 0)
        require(arm.starts == before+1)
        if not arm.pending:
            return d
    raise ArithmeticError('wait exceeded')

def check(n, bits, verbose=False):
    D = 1 << bits
    h = isqrt(7*D*D)
    r,s = 0,3
    arms = [Arm(Fraction(2),2,D) for _ in range(2)]
    fixed = Arm(Fraction(2),2,D)
    holds = [0,0]
    longest = [0,0]
    for k in range(n):
        den = 4**(k+1)
        for i,arm in enumerate(arms):
            m = (2*i-1)*r
            wm,wp = sorted([m*h,m*(h+1)])
            for j,c in enumerate([0,0,81,256]):
                lo = (D*den//2+wm)*c//(337*den)
                hi = ceil((D*den//2+wp)*c,337*den)
                if i==0 and k<=3:
                    fixed.advance(lo,hi)
                    if verbose and k==3 and j>=2:
                        print('A fixed tick',j,'starts',fixed.starts,'full',fixed.count,
                              'cumulative',fixed.lo/D,'mass',fixed.count+sum(a for a,_ in fixed.pending)/D)
                d = serve(arm,lo,hi)
                holds[i]+=d
                longest[i]=max(longest[i],d)
                require(arm.count==arm.starts==arm.lo//D==arm.hi//D)
                if verbose and k==3 and j>=2:
                    print('AB'[i],'held tick',j,'wait',d,'stored',arm.count)
        require(sum(arm.count for arm in arms)==k)
        r,s = s,s-16*r
    require(fixed.stop()==(1,0,2,1))
    return ([a.count for a in arms],holds,longest)

if __name__ == '__main__':
    for n in (4,64,2049,6000):
        ans = check(n,96,n==4)
        require(check(n,192)==ans)
        print(n,'blocks, records, extra ticks, max wait',*ans)
