"""Finite exact cross-checks for the R3.1 corrections. Python standard library only."""
from fractions import Fraction as Q
from math import gcd


def require(cond):
    if not cond:
        raise ArithmeticError("R3.1 cross-check failed")


def sign(a, b):
    """Sign of a + sqrt(7) b for integers a, b."""
    if a < 0:
        return -sign(-a, -b)
    if b >= 0:
        return int(a > 0 or b > 0)
    return (a*a > 7*b*b) - (a*a < 7*b*b)


def sq(t):
    x, y = t
    return (x*x + 7*y*y, 2*x*y)


def blocks(n):
    u, v, q, z = 1, 0, 1, 0
    xa, xb, ya, yb = 1, 0, -1, 0
    totals = {1: [0, 0], 2: [0, 0]}
    for j in range(n):
        require(u*u + 7*v*v == q)
        # Direct rotation of the two ports and independent complex power.
        require((xa, xb) == (u, v) and (ya, yb) == (-u, v))
        require((u, -v) == (-ya, -yb) and sq((u, -v)) == sq((ya, yb)))
        require((xa+ya, xb+yb, xa-ya, xb-yb) == (0, 2*v, 2*u, 0))
        for price, counts in totals.items():
            contacts = []
            for i, e in enumerate([1, -1]):
                require(sq([(xa, xb), (ya, yb)][i]) == (q, 2*e*u*v))
                require(sign(q, 2*e*u*v) > 0)
                m = price * (counts[i]+1)
                early = sign((337*j + 81 - 674*m)*q, 2*e*(337*z + 81*u*v))
                late = sign((j + 1 - 2*m)*q, 2*e*(z+u*v))
                require(0 not in (early, late) and early <= late)
                if late > 0:
                    counts[i] += 1
                    contacts.append(('AB'[i], 'early' if early > 0 else 'late'))
                for boundary, direction in [(counts[i], 1), (counts[i]+1, -1)]:
                    require(sign((j+1-2*price*boundary)*q, 2*e*(z+u*v)) == direction)
            if price == 1:
                require(sum(counts)==j and len(contacts)==int(j>0))
                if j == 1:
                    require(contacts==[('B','late')] and 16*(z+u*v)==-3*q)
                    require(sign(-16,9)>0)
            elif j <= 1:
                require(contacts==[] and sum(counts)==0)
        xa, xb, ya, yb = -3*xa-7*yb, -3*xb-ya, 7*xb-3*ya, xa-3*yb
        u, v, q, z = -3*u-7*v, u-3*v, 16*q, 16*(z+u*v)
    require(totals=={1:[511,512],2:[255,256]})
    print("Exact Q(sqrt(7)) port and dose checks:", n, "blocks. Counts by price in units of T:",totals)
    print("First two blocks at P=T: no mark, B late. At P=2T: no marks. At g=3 the only start is full.")


def debit():
    tested = 0
    for m in range(2, 20):
        for j in range(1, m):
            if gcd(j, m) != 1:
                continue
            for t in (Q(j,m), Q(-j,m)):
                a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
                require(a>0 and 0<b*b<1 and a*a+b*b==1)
                threshold = a*a/2
                first, bank = b*(a*b)+a, a*(a*b)-b
                require(first==a*(1+b*b) and bank==-b**3)
                amplitudes, outcomes = [], []
                for d, passive in [(b,0), (0,b)]:
                    require(3+b*b+d*d+passive*passive == 3+2*b*b)
                    f2 = b*(a*(-d)+bank)-a
                    loss = d*d-bank*bank
                    require(f2==-a*b*d-b**4-a and loss==d*d-b**6 and bank!=0)
                    require(first**2>threshold and f2**2>threshold)
                    require(loss>0 if d==b else loss<0)
                    amplitudes.append(f2)
                    outcomes.append((int(b*b>0),int(loss>0)))
                require(amplitudes[0]-amplitudes[1]==-a*b*b < 0)
                require(outcomes==[(1,1),(1,0)])
                tested += 1
    print("Exact rational pairs of preparations:", tested, "including both signs of beta. Both pass the second threshold. Funded ranks (1,1) and (1,0).")


def waits():
    n = 0
    for g in [Q(1), Q(3,2), Q(2), Q(3)]:
        for k in [Q(5,4), Q(3,2), Q(2), Q(4)]:
            pauses = []
            require(max(pauses,default=(0,0))==(0,0))
            for v in [Q(1),Q(1,2),Q(1,3),Q(1,8),Q(1,32),Q(1,128),Q(1,256)]:
                x = 1-max(0,1-g*v)**2
                cell = x
                completion = 0
                while cell < 1:
                    cell = 1-(1-cell)*max(0,1-k*cell)**2
                    completion += 1
                    require(completion<=8)
                held = 0
                start = x
                while True:
                    held += 1
                    if k*start>=1:
                        break
                    start = 1-(1-start)*(1-k*start)**2
                    require(held<=8)
                require(held==max(1,completion))
                require((completion==0)==(x==1))
                require(all((held>m)==(completion>m) for m in range(1,10)))
                pauses.append((completion,held))
                require(max(b for a,b in pauses)==max(1,max(a for a,b in pauses)))
                n += 1
    print("Exact rational starts:", n, "including immediate completion. Empty schedule (0,0). A single full start (0,1).")


if __name__=="__main__":
    blocks(1024)
    debit()
    waits()
    print("PASS")
