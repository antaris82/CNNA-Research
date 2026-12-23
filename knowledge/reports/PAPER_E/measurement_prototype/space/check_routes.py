"""Reproduce the two delay settings. Uses Python 3 standard library only."""
import sys
from pathlib import Path
from fractions import Fraction as Q

sys.dont_write_bytecode = True
home = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(home / p) for p in ("front", "train", "serial")]
import check_front as walk
import check_train as writer
from audit_lags import sgn
sys.path.insert(0,str(home))
from check_lags import sign


def route_check():
    word, seed = [], (writer.Q(Q(1), Q(0)), writer.Q(Q(-1), Q(0)))
    for _ in range(10):
        word.extend([writer.blank, writer.blank,
                     tuple(x.scale(writer.c**3) for x in seed),
                     tuple(x.scale(-writer.c) for x in seed)])
        seed = writer.rotate(*seed)
    x, y, feed, pair = writer.prepare(word)
    samples = [writer.blank]
    while feed:
        samples.append(pair)
        a, b, *feed = feed
        u, y = writer.forward(x, y)
        v, y = writer.forward(a, y)
        x, pair = b, ((v+u).scale(Q(1,2)), (v-u).scale(Q(1,2)))
    assert samples[1:] == word and pair == writer.blank
    m, d = 7, 50
    for origin in (0,-d):
        field = {}
        for t, (left,right) in enumerate(samples):
            if (left,right) != writer.blank:
                field[origin-t], field[origin+t] = (right, walk.Z), (walk.Z, left)
        a, b = m+d+origin, m+d-origin
        assert origin-a == -(m+d) and origin+b == m+d
        energy = walk.total(field)
        assert energy == (10*writer.gain,0)
        first = [None,None]
        for t in range(b+len(samples)+4):
            observed = field.get(-(m+d),walk.DARK)[1], field.get(m+d,walk.DARK)[0]
            for i,delay in enumerate((a,b)):
                expect = samples[t-delay][i] if 0 <= t-delay < len(samples) else walk.Z
                assert observed[i] == expect
                if first[i] is None and observed[i] != walk.Z:
                    first[i] = t
            assert walk.total(field) == energy
            field = walk.word(field,walk.U,walk.U)
        assert first == [3+a,3+b]
        print('source',origin,'fixed cells',(-(m+d),m+d),'delays',(a,b),'first outgoing',first)


def lab_check():
    for d in range(1,17):
        stamps = set()
        for x in range(-50,51):
            pair = abs(x),abs(x+d)
            assert pair not in stamps
            stamps.add(pair)
        for a,b,D in [(2*d,d,d),(2*d,0,2*d),(d,0,3*d)]:
            f = lambda i: i-max(-a,min(i,b))
            assert f(-d)==f(0)==0 and f(2*d)-f(-2*d)==D
            assert all(0<=f(j+1)-f(j)<=1 for j in range(-4*d,4*d))
            assert (2*d)**2-D**2 == {d:3,2*d:0,3*d:-5}[D]*d*d
    print('Three charts for m=d: moved squared intervals in units of d^2 = +3, 0, -5')
    for D in (33, Q(10_000_000_000,299_792_458), 34):
        for v in (-1,0,1):
            assert v*v-D*D <= -1088
            assert (100+v)**2-D*D >= 8645
            for sign in (-1,1):
                t = 100+v if sign==1 else v
                tp,xp = (5*t-3*D)/4, (5*D-3*t)/4
                assert tp**2-xp**2 == t*t-D*D
    print('Conditional intervals in light-ns squared: balanced <= -1088, shifted >= 8645')


def direct_slots(M):
    # Independent route from the signed port, with both contacts paid in order.
    ax,ay,bx,by = 1,0,-1,0
    rest = [(0,0),(0,0)]
    recorded = [{},{}]
    unit = 674
    for k in range(M+26):
        for i,(x,y) in enumerate(((ax,ay),(bx,by))):
            a,b = rest[i]
            for t,portion in [(3,81),(4,256)]:
                a += portion*(x*x+7*y*y)
                b += portion*2*x*y
                if sign(a-unit,b) >= 0:
                    assert k not in recorded[i]
                    recorded[i][k] = 4*k+t
                    a -= unit
                assert sign(a,b)>=0 and sign(a-unit,b)<0
            rest[i] = 16*a,16*b
        ax,ay,bx,by = -3*ax-7*by,-3*ay-bx,7*ay-3*bx,ax-3*by
        unit *= 16
    return recorded


def raw_times(M=2047):
    # The ideal doubled phase and the compensated cumulative credit of each arm.
    # No angle rounding or floating point comparison enters a mark.
    u,v,h = 1,0,1
    P = [0,0]
    Qr = [0,0]
    ticks = [dict(),dict()]
    for k in range(M+26):
        for i,sgn_i in enumerate((-1,1)):
            a,b = P[i],Qr[i]
            late = sgn(a-h,b+sgn_i*v) >= 0
            early = sgn(337*(a-2*h)+81*h,337*b+81*sgn_i*v) >= 0
            if late:
                ticks[i][k] = 4*k+(3 if early else 4)
            assert not early or late
            P[i],Qr[i] = 8*(a+h-2*h*int(late)), 8*(b+sgn_i*v)
        u,v,h = u-21*v,3*u+v,8*h
    assert ticks == direct_slots(M)
    A,B = ticks
    times = set(A.values())
    result = []
    for lag in (0,1,2,25):
        result.append(sum(k in B and k+lag in A for k in range(1,M+1)))
    exact = sum(B[k]+100 in times for k in B if 1<=k<=M)
    assert exact == sum(k in B and k+25 in A and A[k+25]==B[k]+100 for k in range(1,M+1))
    print('B(k)A(k+lag) for lags 0,1,2,25 on',M,'anchors:',result)
    print('Equal raw ticks after transfer, same slot required:',exact)
    assert result == [0,474,939,506] and exact == 193


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    route_check()
    lab_check()
    raw_times()
