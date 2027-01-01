from fractions import Fraction as F
c,d,w = F(-3,4),F(7,32),F(7,64)
def run(xs):
    m = F(0)
    out = []
    for j in range(0,len(xs),2):
        before = w*m*m
        raw = []
        for x in xs[j:j+2]:
            raw.append(c*x+d*m)
            m = -2*x+c*m
        u,v = raw
        a,b = (v+u)/2,(v-u)/2
        assert before+sum(t*t for t in xs[j:j+2]) == 2*(a*a+b*b)+w*m*m
        assert a*a-b*b == u*v
        out.append((a,b,m))
    return out
count=0
for n in range(13):
    for i in range(-5,6):
        for j in range(-5,6):
            for delay in [0,1]:
                a,z=F(i,3),F(j,3)
                xs=[0,0]+[0]*delay+[a]+[0]*(2-delay+2*n)+[z]+[0]*10
                t=run(xs)
                assert run([0,0]+xs)[1:]==t
                assert t[n+1][2]==-2*a*c**(1-delay+2*n)
                count+=1
for xs in [[0,0,1,0,0,1],[0,0,0,1,0,1]]:
    t=run(xs+[0]*6)
    print(t[2])
    assert all(a*b!=0 for a,b,m in t[1:])
assert run([0,0,1,0,0,1])[2][:2]==(F(-171,512),F(-339,512))
assert run([0,0,0,1,0,1])[2][:2]==(F(-55,128),F(1,128))
print(count,'histories passed')
base=[0,0,1,0,0,1]
print('shift by one',run([0]+base+[0])[-1])
