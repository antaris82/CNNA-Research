"""Exact trace recovery from four signed returns in the two-rotation model."""
from fractions import Fraction as F
from itertools import combinations


def check(q, m, l):
    u, v, r = F(m-q, q*(m-1)), F(l-m, m*(l-1)), F(q-1, q)
    A = r*F(m-1, m)
    p, w = u*(1-u), v*(1-v)
    # One double turn per plane in the scaled basis of transport/joint_clock.py.
    def cycle(col):
        h, k, c, t = col
        b = k + r*r*c
        h, k = ((1-8*p)*h + 4*u*(1-2*u)*b,
                k - 8*p*b - 4*(1-u)*(1-2*u)*h)
        z = c + k
        return h, k, c-8*w*z+4*w*(1-2*v)*t, (1-8*w)*t-4*(1-2*v)*z

    columns = [tuple(F(int(i == j)) for i in range(4)) for j in range(4)]
    edge, traces = [], []
    for _ in range(13):
        edge.append(1-A + A*columns[0][0])
        traces.append(sum(columns[i][i] for i in range(4))/4)
        columns = [cycle(x) for x in columns]

    m1 = 1-edge[1]
    m2 = (edge[2]-1+4*m1)/2
    m3 = (1-edge[3]-9*m1+12*m2)/4
    m4 = (edge[4]-1+16*m1-40*m2+32*m3)/8
    det = m1*m3 - m2*m2
    assert det > 0
    B = (m1*m4 - m2*m3)/det
    C = (m2*m4 - m3*m3)/det
    x, y, a, b = F(1), F(0), F(1), F(-1)
    assert traces[0] == 1
    for target in traces[1:]:
        assert a + b*B/2 == target
        x, y, a, b = a, b, 2*(a+b*C)-x, 2*(b-a-b*B)-y
    return len(traces)


if __name__ == "__main__":
    triples = list(combinations(range(2, 14), 3))
    total = sum(check(*triple) for triple in triples)
    print(len(triples), "triples,", total, "rational normalized traces")
