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

def revision_windows():
    heights = [Q(n,8) for n in (1,7,13,15,20)]
    changes = [y-x for x,y in zip(heights,heights[1:])]
    check(changes == [Q(3,4),Q(3,4),Q(1,4),Q(5,8)])
    check([i for i,d in enumerate(changes) if d<Q(1,2)] == [2])
    print("B 8         first valid window [t2,t3], exact rises", *changes)

def sibling_phase():
    for q in range(2,103):
        a=Q(1,q)
        check(a*a*(1-2*a)==Q(q-2,q**3))
    # For q=2 the collective mode is one. Coordinates are in Q(sqrt(3)).
    def mul(z,w):
        a,b=z
        c,d=w
        return (a*c+3*b*d,a*d+b*c)
    def sq(z):
        x,y=z
        u,v,w=mul(x,x),mul(y,y),mul(x,y)
        return (u[0]-v[0],u[1]-v[1]),(2*w[0],2*w[1])
    half=Q(1,2)
    a=((0,half),(half,0))
    z=sq(sq(a))
    check(z==((-half,0),(0,half)))
    check(sq(z)==((-half,0),(0,-half)))
    print("B 12        101 exact root checks, q=2 fourth power (-1/2,+sqrt(3)/2), doubled angle excluded")

def stage_checks():
    def plus(x,y):
        return [[a+b for a,b in zip(u,v)] for u,v in zip(x,y)]
    def divide(x,d):
        return [[Q(a,d) for a in row] for row in x]
    basis=eye(5)
    zero=[[Q(0)]*5 for _ in range(5)]
    def response(arms):
        mat=zero
        for j in arms:
            e=[u-v for u,v in zip(basis[j],basis[0])]
            mat=plus(mat,outer(e,e))
        return mat
    births=0
    exterior=0
    for mask in range(16):
        B={j for j in range(1,5) if mask & (1<<(j-1))}
        L=response(B)
        one=[Q(j in B) for j in range(5)]
        diag=[[a*one[i] for a in row] for i,row in enumerate(basis)]
        P=sub(diag,divide(outer(one,one),len(B))) if B else zero
        H=divide(sub(L,P),len(B)+1)
        S,I=sub(H,P),plus(H,P)
        check(matmul(P,H)==matmul(H,P)==zero)
        check(matmul(S,S)==matmul(I,I)==I and I!=basis)
        check(matmul(I,[[Q(1)]]*5)==[[Q(0)]]*5)
        for j in range(1,5):
            if j not in B:
                check(I[j]==zero[j])
                exterior+=1
                continue
            J=comm(L,response(B-{j}))
            check(plus(matmul(S,J),matmul(J,S))==zero)
            M=matmul(P,matmul(response({j}),H))
            N=matmul(H,matmul(response({j}),P))
            check(matmul(M,M)==matmul(N,N)==zero)
            check(divide(J,len(B))==sub(M,N))
            check(plus(matmul(sub(M,N),sub(M,N)),matmul(plus(M,N),plus(M,N)))==zero)
            births+=1
    check((births,exterior)==(32,32))
    print("C 4         16 stages, 32 exterior checks and 32 births including empty predecessor. No ambient identity.")

def zorn_checks():
    def add(*vs):
        return tuple(sum(row) for row in zip(*vs,strict=True))
    def scale(a,x):
        return tuple(a*v for v in x)
    def cross(x,y):
        return tuple(x[i]*y[j]-x[j]*y[i] for i,j in [(1,2),(2,0),(0,1)])
    def quat(q,r):
        a,b,v,w=q[0],r[0],q[1:],r[1:]
        return (a*b-dot(v,w),)+add(scale(a,w),scale(b,v),cross(v,w))
    def conj(h):
        return h[:1]+scale(-1,h[1:])
    def phi(h,k):
        return h[0]+k[0],add(scale(-1,h[1:]),k[1:]),add(h[1:],k[1:]),h[0]-k[0]
    def zprod(z,w,e,f):
        a,x,y,d=z
        b,u,v,g=w
        return (a*b+dot(x,v),add(scale(a,u),scale(g,x),scale(e,cross(y,v))),
                add(scale(b,y),scale(d,v),scale(f,cross(x,u))),d*g+dot(y,u))
    def norm(z):
        a,x,y,d=z
        return a*d-dot(x,y)
    wrong={s:0 for s in product([-1,1],repeat=2)}
    vectors=[tuple(row) for row in eye(8)]+[tuple(Q(2*k-1,k+2) for k in range(8))]
    for m,n in product(vectors,repeat=2):
        h,k,u,t=m[:4],m[4:],n[:4],n[4:]
        z,w=phi(h,k),phi(u,t)
        full=phi(add(quat(h,u),quat(conj(t),k)),add(quat(t,h),quat(k,conj(u))))
        check(norm(z)==dot(h,h)-dot(k,k) and norm(full)==norm(z)*norm(w))
        for s in wrong:
            wrong[s]+=int(zprod(z,w,*s)!=full)
    check([s for s in wrong if not wrong[s]]==[(-1,1)])
    print("C 9         64 ordered basis pairs + 17 further rational pairs. Sign mismatches",wrong)


if __name__=="__main__":
    stream_tests()
    tails()
    shells()
    compress()
    phases()
    revision_windows()
    sibling_phase()
    stage_checks()
    zorn_checks()
