"""Fixed silent intervals under H12, including both empty input rows. No H13 scheduling."""
from fractions import Fraction
from math import isqrt
from settled import Arm, ceil, require

def check(n, bits, pads):
    d = 1 << bits
    h = isqrt(7*d*d)
    arms = [[Arm(Fraction(2),2,d) for _ in range(2)] for _ in pads]
    counts = [[0]*5 for _ in pads]
    r,s,den = 0,3,4
    for k in range(n):
        low, high = sorted([r*h, r*(h+1)])
        dose = [[(0,0),(0,0)] + [((d*den//2+a)*c//(337*den),
            ceil((d*den//2+b)*c,337*den)) for c in (81,256)]
                for a,b in [(-high,-low),(low,high)]]
        for L,pair,line in zip(pads,arms,counts):
            events = 0
            for arm,inputs in zip(pair,dose):
                before=arm.count
                for j,(lo,hi) in enumerate(inputs):
                    arm.advance(lo,hi)
                    if j>=2:
                        for _ in range(L):
                            arm.advance(0,0)
                        require(arm.lo//d == arm.hi//d)
                        line[3] += bool(arm.pending)
                        line[4] += arm.count != arm.lo//d
                events += arm.count-before
            if k==0:
                require(events==0)
            elif events!=1:
                line[0]+=1
                line[1]+=events==0
                line[2]+=events>1
        r,s,den = s,s-16*r,4*den
    return counts

if __name__=='__main__':
    pads=range(9)
    ans=check(6000,96,pads)
    require(check(6000,192,pads)==ans)
    print("6000 blocks, startup excluded for event totals. 96 and 192 binary places agree.")
    print("L  wrong  empty  multiple  unsettled_arm_contacts  arm_floor_mismatches")
    for L,line in zip(pads,ans):print(L,*line)
