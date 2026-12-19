from fractions import Fraction as F
for n in range(16):
    x=[F(0)]*n+[F(1)]
    y=[F(0)]*n+[F(-1)]
    assert x[:n]==y[:n] and sum(t*t for t in x)==sum(t*t for t in y)==1
    for j in range(-32,33):
        a=F(j,16)
        assert max(abs(x[n]-a),abs(y[n]-a))>=1
    assert max(abs(x[n]),abs(y[n]))==1
print('PASS rational signed-pulse fixture: unit minimax error attained by zero at every tested horizon.')
