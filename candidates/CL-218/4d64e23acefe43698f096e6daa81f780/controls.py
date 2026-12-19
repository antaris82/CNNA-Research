from fractions import Fraction as F

def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def trans(A):
    return [list(row) for row in zip(*A)]

def det(A):
    if not A:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]]) for i,x in enumerate(A[0]))

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

def mat(alpha):
    return [[4*alpha-1,2*alpha],[-2,-1]]

def sub(A,B):
    return [[a-b for a,b in zip(u,v)] for u,v in zip(A,B)]

def blocks(A,B,C,D):
    return [a+b for a,b in zip(A,B)]+[c+d for c,d in zip(C,D)]

I=[[1,0],[0,1]]
O=[[0,0],[0,0]]
D=[[1,1],[0,0]]
total=0
for p in range(2, 66):
    for q in (p+1, 2*p, 3*p+1):
        for m in (q+1,q+7,2*q):
            l=F((p-1)*(q-p),p*p*(q-1))
            mu=F(m-q,q*(m-1))
            rho=F(p-1,p)
            A=mul(mat(l),mat(l)); B=mul(mat(mu),mat(mu))
            C=[[0,0],[rho,rho*mu]]
            U=blocks(A,mul(sub(A,I),C),O,I)
            T=blocks(I,O,mul(sub(B,I),D),B)
            V=mul(T,U)
            e=rho*l
            G=[[1,l,e,mu*e],[l,l,e,mu*e],[e,e,e,mu*e],[mu*e,mu*e,mu*e,mu*e]]
            assert det(G)==(1-l)*(l-e)*e*mu*(1-mu)*e>0
            assert mul(mul(trans(U),G),U)==G
            assert mul(mul(trans(T),G),T)==G
            assert mul(mul(trans(V),G),V)==G
            a,b=8*l*(1-l),8*mu*(1-mu)
            num=2*(a+b)-a*b*rho
            prod=4*a*b*(1-rho)
            for x in (-3,-1,0,1,7):
                shifted=[[(1+x)*(i==j)-V[i][j] for j in range(4)] for i in range(4)]
                assert det(shifted)==x**4+num*x*x*(x+1)+prod*(x+1)**2
            measured=1-mul(G,V)[0][0]
            assert measured==a+b*rho*l*(5-20*l+16*l*l)
            total+=1
print(f'{total} exact arity triples: positive frame determinant, isometric substeps, characteristic polynomial and actual first read.')
for p in (2,4,8,16,32,64,128):
    # Finite edge/compensation model: root deficit, collateral roots and all deeper tails.
    root_difference_sq=F(1,p)**2
    collateral_root_sq=F(p-1,p*p)
    all_deeper_tail_sq=F(1,p)
    assert root_difference_sq+collateral_root_sq+all_deeper_tail_sq==F(2,p)
    assert (p-1)*F(1,p)==F(p-1,p)
print('7 finite cone-scale controls: exact energy defect 2/p despite the persistent root compensation sum.')
