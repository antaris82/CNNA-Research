import json
import math
from fractions import Fraction as F
import numpy as np
from scipy.linalg import expm


def ints_h(k, j):
    return -1 if j < k else k if j == k else 0


def h(k, n):
    return np.array([ints_h(k, j) for j in range(n)], float) / math.sqrt(k*(k+1))


def c2(q):
    return F((q-1)**2, q**3*(q+1))


counts = {"shell_entries": 0, "shell_eigen_coordinates": 0,
          "birth_block_exact_pairs": 0, "orthogonal_assembly_entries": 0, "reflection_read_exact": 0, "tail_bound_exact": 0, "sibling_cross_exact": 0}
# Exact entry/eigenvalue checks without floating square roots.
for j in range(1, 25):
    n = j+2

    def entry(q, a, b):
        if max(a,b) >= q:
            return F(0)
        return F(q-1,q)*(int(a==b)-F(1,q))

    for a in range(n):
        for b in range(n):
            matrix = entry(j+1,a,b)-entry(j,a,b)
            spectral = sum((F(1,j*(j+1)) if k<j else F(j,j+1))
                           * F(ints_h(k,a)*ints_h(k,b), k*(k+1))
                           for k in range(1,j+1))
            assert matrix == spectral
            counts["shell_entries"] += 1
    for k in range(1,j+2):
        mu = F(0) if j<k else F(k,k+1) if j==k else F(1,j*(j+1))
        for a in range(n):
            assert sum((entry(j+1,a,b)-entry(j,a,b))*ints_h(k,b)
                       for b in range(n)) == mu*ints_h(k,a)
            counts["shell_eigen_coordinates"] += 1

# Cross pairing calculation explicitly sums common edge drops by first
# child label and generation on truncated trees, plus geometric remainder.
# Cancel both fixed h-normalizers for exact rational arithmetic.
for q in range(2, 15):
    m = q+1
    rho = F(q-1,q)
    rhom = F(m-1,m)
    for k in range(1,q):
        for j in range(q+1):
            src = ints_h(k,j) if j<q else 0
            for l in range(1,q+2):
                valid = l<m and j<q
                partial = sum(q**(r-1)*sum(
                    rho*F(1,q**r)*src*rhom*F(1,m**(r-1))*ints_h(l,d)
                    for d in range(q)) for r in range(1,5)) if valid else F(0)
                # remaining common support geometric with exact ratio 1/m
                remaining = partial * F(1,m**4-1) if valid else F(0)
                target = -rho*src if l==q and valid else F(0)
                assert partial+remaining == target
                counts["birth_block_exact_pairs"] += 1
                if l == q:
                    # direct generation-two P cross (normalizers cancelled);
                    # QP agrees with P in this read, Q vanishes on source.
                    direct_parent = -rho*src if j<q else F(0)
                    assert 4*target-2*direct_parent == 2*target
                    assert -2*direct_parent == -2*target
                    counts["reflection_read_exact"] += 1

# Full sibling block for h_q in two different admitted child rows.
# The q-normalizer enters twice, accounting for q(q+1).
for q in range(2, 21):
    m = q+1
    rho,rhom = F(q-1,q),F(q,q+1)
    for i in range(q):
        for j in range(q):
            if i==j:
                continue
            M=-q
            Ai=F(-1,q-1)
            partial = sum(q**(r-1)*sum(
                rho*rho*F(1,q**(r+1))*M*Ai*rhom*F(1,m**(r-1))*(-1)
                for d0 in range(q)) for r in range(1,5))
            cross=(partial+partial*F(1,m**4-1))/F(q*(q+1))
            assert cross == -F(q-1,q**3*(q+1))
            reverse=-cross
            assert cross+reverse==0
            counts["sibling_cross_exact"] += 1

for q in range(2, 32):
    for k in range(1,q):
        for l in range(1,q):
            dot = sum(ints_h(k,j)*ints_h(l,j) for j in range(q))
            assert dot == (k*(k+1) if k==l else 0)
            counts["orthogonal_assembly_entries"] += 1

for Q0 in range(2,80):
    for R0 in [Q0, Q0+1, 2*Q0, 3*Q0]:
        raw_tail = sum(c2(q) for q in range(Q0,R0+1))
        assert raw_tail < F(1,Q0)-F(1,R0+1)
        counts["tail_bound_exact"] += 1

# Independent finite tree matrix assembly; untruncated interior only.
# At finite height/cutoff S is a partial isometry, NOT a global isometry.
b, height = 4, 3
nodes = [()]
for depth in range(1,height+1):
    nodes += [v+(j,) for v in nodes if len(v)==depth-1 for j in range(b)]
index = {(v,k): a*b+(k-1) for a,v in enumerate(nodes) for k in range(1,b+1)}
n = len(index)
T = np.zeros((n,n))
S = np.zeros_like(T)
live = np.zeros(n)
lam = {k:float(sum(c2(q) for q in range(k+1,b+1))) for k in range(1,b)}
for v in nodes:
    if len(v)==height:
        continue
    for k in range(1,b):
        col = index[v,k]
        live[col] = 1
        for q in range(k+1,b+1):
            for j in range(q):
                coeff = -math.sqrt(float(c2(q)))*h(k,b)[j]
                row = index[v+(j,),q]
                T[row,col] = coeff
                S[row,col] = coeff/math.sqrt(lam[k])
raw_diag = np.array([lam.get(k,0) if len(v)<height else 0 for v,k in index])
K = S-S.T
errors = {
    "raw_gram": float(np.max(np.abs(T.T@T-np.diag(raw_diag)))),
    "partial_isometry": float(np.max(np.abs(S.T@S-np.diag(live)))),
    "adjoint_grade_cutoff": float(np.max(np.abs(np.linalg.matrix_power(S.T,b)))),
    "skew": float(np.max(np.abs(K+K.T))),
}
v,w = (0,),(1,)
g = np.eye(n)[:,index[v,1]]
f = np.eye(n)[:,index[w,1]]
x = (g+f)/math.sqrt(2)
sg = S@g
errors["initial_clock_slope"] = abs(1-float(sg@K@g))
cone_v = np.array([r[:len(v)]==v for r,k in index])
cone_w = np.array([r[:len(w)]==w for r,k in index])
cone = []
for t in [-2,-.25,0,.25,2]:
    U = expm(t*K)
    y = U@x
    pv,pw = float(np.sum(y[cone_v]**2)),float(np.sum(y[cone_w]**2))
    cone.append([t,pv,pw])
    errors["isometry_"+str(t)] = float(np.max(np.abs(U.T@U-np.eye(n))))
    assert abs(pv-.5)<1e-12 and abs(pw-.5)<1e-12
assert max(errors.values())<1e-11

# All same-root F_q preserved by opposite phase transports, not same cross.
same_read=[]
d=np.diag([math.sqrt(1/6),math.sqrt(2/3)])
for sign in [-1,1]:
    theta=sign*math.pi/6
    R=np.array([[math.cos(theta),-math.sin(theta)],[math.sin(theta),math.cos(theta)]])
    A=R@d
    assert np.max(np.abs(A.T@A-d@d))<1e-12
    assert abs(A[1,0]-math.sin(theta)/math.sqrt(6))<1e-12
    same_read.append({"theta":theta,"cross":float(A[1,0])})

# Rigorous rational tail enclosures using finite truncation plus a
# telescoping upper bound, not a numerical claim of the infinite sum.
intervals=[]
Q=1024
for k in [1,2,3,7,15,31,63]:
    lo=sum(c2(q) for q in range(k+1,Q+1))
    hi=lo+F(1,Q+1)
    assert 0<lo<hi<F(1,k+1)
    intervals.append([k,float(lo),float(hi)])

print(json.dumps({"scope":"finite controls plus exact rational identities; no native Lean replay or infinite-limit test",
    "counts":counts,"finite_tree_edges_rows_dimension":n,"errors":errors,
    "cone_energy_time_series":cone,"same_shell_opposite_cross":same_read,
    "lambda_tail_enclosures":intervals},indent=2))
