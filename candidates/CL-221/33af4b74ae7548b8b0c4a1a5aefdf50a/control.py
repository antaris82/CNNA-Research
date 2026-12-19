from fractions import Fraction as Q

def w(v):
    x, y = v
    return -x/2 - 3*y/8, 2*x - y/2

def pair(v, u):
    return v[0]*u[0] + Q(3, 16)*v[1]*u[1]

a = Q(1), Q(0)
b, c = w(a), w(w(a))
assert w(c) == a
assert b[0] == c[0] == Q(-1, 2) and b[1] == -c[1]
assert [pair(x, x) for x in (a, b, c)] == [1, 1, 1]
assert [pair(a, b), pair(a, c), pair(b, c)] == [Q(-1, 2)] * 3
assert Q(3, 16)*b[1]**2 == Q(3, 16)*c[1]**2 == Q(3, 4)
outputs = w(b)[0], w(c)[0]
mid = sum(outputs)/2
assert outputs == (Q(-1, 2), 1)
assert mid == Q(1, 4) and all(abs(x-mid) == Q(3, 4) for x in outputs)
pairs = [(q, m) for q in range(2, 128) for m in range(q+1, 128)
         if Q(m-q, q*(m-1)) == Q(1, 4)]
assert pairs == [(2, 3), (3, 9)]
print("rational contrast orbit", a, b, c, "next", outputs, "midpoint", mid, "error", Q(3, 4))
print("bounded arity fixture 2 <= q < m < 128:", pairs)
print("CONTROL_PASS (matrix fixture only; universal proof is the Lean replay)")
