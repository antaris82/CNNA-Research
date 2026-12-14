from fractions import Fraction as F
from itertools import permutations, product

def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

def sub(A,B):
    return [[a-b for a,b in zip(row,other)] for row,other in zip(A,B)]

def transpose(A):
    return list(map(list,zip(*A)))

pairs = triples = 0
for P in range(2, 65):
    r = min(P, 3)
    l, g = F(P-1, P**3), -F(1,P-1)
    h, d = l*(1-l), -l*l*g
    V = [[F(1) if i==j else g for j in range(r)] for i in range(r)]
    W = [[h if i==j else d for j in range(r)] for i in range(r)]
    G = [row+[F(0)]*r for row in V]+[[F(0)]*r+row for row in W]
    K=[]; C=[]
    for i in range(r):
        A=[[F(0)]*(2*r) for _ in range(2*r)]
        S=[[F(0)]*r for _ in range(r)]
        A[r+i][:r]=V[i][:]
        A[i][r:]=[-w for w in W[i]]
        S[i]=[l*v for v in V[i]]
        K.append(A); C.append(S)
        assert mm(transpose(A),G)==[[-x for x in row] for row in mm(G,A)]
    for i,j in permutations(range(r),2):
        bc=mm(V,sub(mm(C[i],C[j]),mm(C[j],C[i])))
        bk=mm(G,sub(mm(K[i],K[j]),mm(K[j],K[i])))
        assert bc[i][j]==bk[i][j]==l*l*g*(1-g*g)
        assert (bc[i][j]!=0)==(P>2)
        assert bk[r+i][r+j]==-g*(h*h-d*d)>0
        if P==2:
            assert all(x==0 for row in bc for x in row)
            assert bk[r+i][r+j]==F(3,256)
        pairs+=1
    if r==3:
        for a,b,c in product(range(-2,3), repeat=3):
            x=(a,b,c)
            squares=sum(t*t for t in x)
            cross=a*b+a*c+b*c
            assert sum(x[i]*V[i][j]*x[j] for i,j in product(range(3),repeat=2))==squares+2*g*cross
            assert sum(x[i]*W[i][j]*x[j] for i,j in product(range(3),repeat=2))==h*squares+2*d*cross
            triples+=1
print(f"{pairs} exact ordered compression and generator pairs; {triples} visible/dark triple energy checks.")
print("Binary: compressed bracket vanishes; generator dark read = 3/256.")
print("These coefficient-model controls are not evidence of native operator realization; the separate Lean replay supplies that binding.")
