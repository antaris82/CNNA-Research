"""Directed integer check of variable pauses, g = kappa = 2.
First full weight and permission to advance are different tests. Samples k,j,arm
are zero-based. The first possible receiver update has index one. Flight offsets
are omitted. Tolerance applies to each cumulative reading, including silence.
"""
from hashlib import sha256
from json import dumps
from math import isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("unresolved enclosure or inconsistent schedule")


def ceil(x, d):
    return -((-x)//d)


def completion(lo, hi, d):
    """First full H12 output on a start. Output weight bounds are monotone."""
    check(0 < lo <= hi < d)
    if 2*lo >= d:
        return 0
    check(2*hi < d)
    x = d-ceil((d-2*lo)**2, d)
    y = d-(d-2*hi)**2//d
    for wait in range(1, 100):
        if 2*x >= d:
            return wait
        check(0 < x <= y and 2*y < d)
        x = d-ceil((d-x)*(d-2*x)**2, d*d)
        y = d-(d-y)*(d-2*y)**2//(d*d)
    raise ArithmeticError("wait exceeded")


def contacts(n, bits):
    d = 1 << bits
    h = isqrt(7*d*d)
    small, large = d//2_000_000, ceil(d, 2_000_000)
    c, s, den = 1, 0, 1
    low, high, mass = [0, 0], [0, 0], [0, 0]
    for k in range(n):
        for j, a in enumerate((0, 0, 81, 256)):
            event = None
            for i, sign in enumerate((-1, 1)):
                x, y = sorted((sign*s*h, sign*s*(h+1)))
                low[i] += (d*den+x)*a//(674*den)
                high[i] += ceil((d*den+y)*a, 674*den)
                lo, hi = low[i]-(mass[i]+1)*d, high[i]-(mass[i]+1)*d
                if hi+large < 0:
                    continue
                check(j >= 2 and event is None and 0 < lo-large <= hi+large < d)
                # The smallest first output beats even the largest excess.
                # Old weights cannot decrease, so no additional start in silence.
                check(d-ceil(max(0,d-2*(lo-large))**2,d) > hi+large)
                nominal = completion(lo,hi,d)
                last = completion(lo-large,hi-small,d)
                first = completion(lo+small,hi+large,d)
                check(first <= nominal <= last)
                event = (i, nominal, last, first)
                mass[i] += 1
            yield k,j,event
        check(sum(mass) == k)
        c,s,den = c-21*s,3*c+s,8*den


def run(rows, robust, transfer):
    gaps, events, t = [], [], 0
    for k,j,event in rows:
        t += 1
        gap = 0
        if event:
            i,nominal,last,_ = event
            gap = max(int(transfer),last if robust else nominal)
            events.append((t+nominal,k,j,i))
        gaps.append(gap)
        t += gap
    check(len({e[0] for e in events}) == len(events) == 5999)
    check(sum(e[-1] for e in events) == 3000)
    return (t,sum(gaps),max(gaps),sha256(bytes(gaps)).hexdigest(),
            sha256(dumps(events,separators=(',',':')).encode()).hexdigest())


if __name__ == "__main__":
    rows = list(contacts(6000,96))
    check(rows == list(contacts(6000,192)))
    print("6000 blocks, 96 and 192 binary places agree. A 2999, B 3000.")
    print("Schedule, ticks, total pauses, longest, SHA256 gaps, SHA256 nominal events")
    for robust in (False,True):
        for transfer in (False,True):
            result = run(rows,robust,transfer)
            if (not robust) and transfer:
                check(result[3:] == (
                    "c776d6cf9198f088011b1fa358bc5884832b9e4ec06c7367ad87520ccd668a24",
                    "e31e8637d7fc7e8de62ae2dfa69d69436b2da64ca84858fe8f374282443e42a6"))
            print("robust" if robust else "nominal", "H13" if transfer else "H12", *result)
    check(all(e[2] == e[3] for _,_,e in rows if e))
    immediate = [sum(1 for _,_,e in rows if e and e[0] == i and e[1] == 0) for i in (0,1)]
    print("immediately saturated A and B", *immediate)
    print("No changes in first completion times throughout cumulative error band +/- 5e-7.")
    check(immediate == [409, 407])
    from variable_check import replay
    for transfer in (False, True):
        # Precompute once. Feed the original H12 receiver its full time series.
        schedule = [max(int(transfer),e[1]) if e else 0 for k,j,e in rows]
        expected = run(rows,False,transfer)
        for bits in (96,192):
            t, counts, longest, events = replay(6000,bits,schedule)
            digest = sha256(dumps(events,separators=(',',':')).encode()).hexdigest()
            check((t,counts,longest,digest) == (expected[0],[2999,3000],expected[2],expected[4]))
        check(t == (34384 if transfer else 33568))
        print("Full receiver replay agrees for both precisions:",t,"ticks")
