from fractions import Fraction as F
c, d = F(-3,4), F(7,32)
a, u = c*d, d*(1+2*d)
cost = F(49105,262144)

def experiment(n, parity, idle, offset=0):
    supply = [c/8]*(7*n)
    source = [a,u+offset]*n
    memory, buffer, sink, history = F(0), (0,0), [], []
    def energy():
        return (sum(x*x for x in supply+source+sink)+memory*memory*d/2
                + 2*sum(x*x+y*y for x,y in history+[buffer]))
    initial = energy()
    if not offset:
        assert initial == n*cost
    for j in range(n+1+idle):
        sink = [memory/8]*7 + sink
        if supply:
            memory = 8*supply[0]
            assert supply[:7] == [memory/8]*7
            supply = [parity*v for v in supply[7:]]
        else:
            memory = F(0)
        history.append(buffer)
        outgoing = []
        for _ in range(2):
            x = source.pop(0) if source else F(0)
            outgoing.append(c*x+d*memory)
            memory = -2*x+c*memory
        y,z = outgoing
        buffer = ((z+y)/2,(z-y)/2)
        assert energy() == initial
    assert history[0] == (0,0) and all(v==(0,0) for v in history[n+1:])
    assert buffer==(0,0) and not memory and not source and not supply
    assert all(v==0 for v in sink[:7*idle])
    return history[1:n+1]

for n in range(17):
    for parity in (-1,1):
        for idle in (0,1,7):
            entries = experiment(n,parity,idle)
            for j,(x,y) in enumerate(entries):
                assert (x,y) == ((F(-21,512),0) if parity**j==1 else (0,F(-147,512)))
        for delta in (F(-1,2**20), F(1,2**20)):
            for x,y in experiment(n,parity,3,delta):
                assert x*y and min(2*x*x,2*y*y)==c*c*delta*delta/2
print("102 calibrated and 68 detuned histories passed")
