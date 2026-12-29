from fractions import Fraction as Q
from itertools import product, permutations

def check(ok):
    if not ok:
        raise ArithmeticError("exact check failed")

def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))

def matmul(a, b):
    return [[dot(x, y) for y in zip(*b)] for x in a]

def sub(a, b):
    return [[x-y for x, y in zip(u, v)] for u, v in zip(a, b)]

def comm(a, b):
    return sub(matmul(a, b), matmul(b, a))

def outer(a, b):
    return [[x*y for y in b] for x in a]

def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]

def stream_tests():
    for length in range(10):
        for p in product([0, 1], repeat=length):
            first = p.index(1) if any(p) else None
            value = Q(1, 2**first) if first is not None else Q(0)
            for k in range(length):
                check((value >= Q(1, 2**k)) == bool(any(p[:k+1])))
            for t in range(length):
                guess = int(any(p[:t+1]))
                pulse = [int(first == i and i <= t) for i in range(length)]
                check(dot(pulse, pulse) == guess)
                check(all(pulse[j] == int(first == j) for j in range(t+1)))
    for k in range(6):
        for b in range(3):
            budget = (b+1)*2**(k+1)
            for jump in (0, 1, 2, 5, 37, 2**budget):
                for H in (lambda n:0, lambda n:n+1, lambda n:2*n+1):
                    t = 0
                    for _ in range(budget):
                        v = max(t, H(t))
                        if b*((v >= jump)-(t >= jump)) < Q(1, 2**k):
                            break
                        t = v
                    else:
                        raise ArithmeticError("window")
    print("B 1-3,8,9   1023 prefixes and 216 monotone step/window tests passed")

def tails():
    for h in range(33):
        check(sum(Q(1, 4**n) for n in range(h)) == Q(4,3)*(1-Q(1,4**h)))
        check(sum(Q(1, 2**n) for n in range(h)) == 2*(1-Q(1,2**h)))
        check(sum(Q(2**n)**2/4**n for n in range(h)) == h)
    for b in range(1,6):
        for m in range(b,8):
            for x in product([-1, 0, 1], repeat=b):
                s = sum(x)
                delta = [Q(s,m)-Q(s,b)]*b + [Q(s,m)]*(m-b)
                check(dot(delta,delta) == s*s*(Q(1,b)-Q(1,m)) <= (1-Q(b,m))*dot(x,x))
    for l,r,k in product(range(13),repeat=3):
        protected = any(all((l+i > r+k-i if left else l+i < r+k-i) for i in range(k+1))
                        for left in (True, False))
        check(protected == (2*max(l,r) > l+r+k))
    print("B 10-12     binary sums, zero padding and 2197 integer ledgers passed")

def gain(x,y,z):
    a,m,h = Q(x,x+1),Q(y,y+1),Q(z,z+1)
    t = 1-m
    return (t/m)**2, a*h*t*t/((1-a*m)*(1-h*m))

def rank(x,y,z):
    widths = (x+1,y+1,z+1)
    n = sum(widths)-2
    Id = eye(n)
    e,f = x,x+y
    def shell(start,w,j):
        v = [-1 if k==start else int(start<k<start+w) for k in range(n)]
        return [Id[j][i]-Q(v[i]*v[j],w) for i in range(n)]
    A,B,C,D = shell(0,x+1,e),shell(x,y+1,e),shell(x,y+1,f),shell(f,z+1,f)
    X = [s-Q(x,x+1)*t for s,t in zip(A,B)]
    Y = [s-Q(z,z+1)*t for s,t in zip(D,C)]
    check(dot(B,X)==dot(C,Y)==dot(B,Y)==dot(X,C)==0)
    def proj(u):
        return sum(dot(u,v)**2/dot(v,v) for v in (C,Y))/dot(u,u)
    check((proj(B),proj(X)) == gain(x,y,z))
    p = (B,X,C,Y)
    G = [[dot(i,j) for j in p] for i in p]
    def simple(i,j):
        I = eye(4)
        return sub(outer(I[i],G[j]),outer(I[j],G[i]))
    basis = {}
    letters = [simple(0,1),simple(2,3)]
    queue = letters[:]
    while queue:
        v = sum(queue.pop(),[])
        for k,r in sorted(basis.items()):
            v = [a-v[k]*b for a,b in zip(v,r)]
        if any(v):
            k = next(i for i,s in enumerate(v) if s)
            v = [a/v[k] for a in v]
            basis[k]=v
            for L in letters:
                queue.append(comm(L,[v[j:j+4] for j in range(0,16,4)]))
    return len(basis)

def shells():
    cases = {(x-1,y,z-1) for triple in [(2,3,6),(2,4,4),(3,3,3)]
             for x,y,z in permutations(triple)}
    check(len(cases)==10)
    hits = set()
    for x,y,z in product(range(1,18),range(2,19),range(1,18)):
        g1,g2 = gain(x,y,z)
        check((g1==g2) == (Q(1,x+1)+Q(1,y)+Q(1,z+1)==1))
        if g1==g2:
            hits.add((x,y,z))
    check(hits==cases)
    check(gain(2,3,2)==(Q(1,9),Q(1,9)))
    check(gain(2,3,3)==(Q(1,9),Q(1,7)))
    neighbours = {(x,y,z+1) for x,y,z in cases}
    for xyz in sorted(cases|neighbours):
        r = rank(*xyz)
        check(r==(4 if xyz in cases else 6))
        print("C 1-2      ",xyz,"rank",r,"gains",*gain(*xyz))
    print("C 1-2       4913 rational triples, 20 independent shell constructions and Lie ranks passed")

def compress():
    for b in range(2,8):
        Id = eye(b+1)
        P = [[(Id[i][j]-Q(1,b) if i*j else Q(0)) for j in range(b+1)] for i in range(b+1)]
        a,r = P[1],[b]+[-1]*b
        x,y = outer(a,r),outer(r,a)
        def D(m):
            return matmul(P,matmul(m,P))
        check(not any(sum(D(x),[])) and not any(sum(D(y),[])))
        check(D(comm(x,y))==outer(a,[k*dot(r,r) for k in a]))
        check(any(sum(D(comm(x,y)),[])))
        for A,B in [(x,y),(y,x)]:
            rho = [Q(i,b) for i in r]
            def term(F,G):
                return matmul(matmul(matmul(matmul(P,F),outer(Id[0],rho)),G),P)
            check(sub(D(comm(A,B)),comm(D(A),D(B)))==sub(term(A,B),term(B,A)))
    print("C 3         compression counterexamples b=2..7 passed")

def phases():
    for t in [Q(1,27),Q(1,9)]:
        check((1-2*t)**2 + 4*t*(1-t)==1)
    for a,b in product([Q(0),Q(1),-Q(1)],repeat=2):
        check((Q(3,5)*a-Q(4,5)*b)**2+(Q(4,5)*a+Q(3,5)*b)**2==a*a+b*b)
    check(2*Q(1,4)**2==Q(1,8))
    check(Q(7,64)**2-Q(1,64)**2==Q(3,256))
    for a,b,c,d in product(range(-2,3),repeat=4):
        plus,minus=(a-d)**2+(b+c)**2,(a+d)**2+(b-c)**2
        check((plus==minus) == (a*d==b*c))
    print("C 7,8,11,12 rotations, loop energy, 625 rows and residual determinant passed")

if __name__=="__main__":
    stream_tests()
    tails()
    shells()
    compress()
    phases()
