# Same-carrier conservative sibling competition and a common reference

Proposed CL-289. Analytic comparison following [CONSERVATION](CONSERVATION.md) and [GLOBAL_TIME](../triple/GLOBAL_TIME.md). The conditional H, J0 and positive weights are retained. The Wold space is already present; no external clock, second physical tensor factor, environment or free coupling parameter is inserted. Selection of the generator is still a new law.

## 1. The genuine equal-energy sibling geometry

Write Q=I-SS*, W=ker S*. For each vertex a with incoming edge p and row e_{a,j}, Q e_{a,j}=e_{a,j}-w_j S p. The row support is exactly the row of outgoing edges. W is the orthogonal direct sum of these row-contrast spaces. Because S is pure, the real carrier is the direct orthogonal sum S^n W (n>=0); the complex positive-energy representation of SPECTRAL_CLOCK is L²((0,2); W_C) with H multiplying by E. Here W refers to the wandering space, not a native word.

For the first two siblings at every vertex, ||Q e_i||²=7/8 and <Qe0,Qe1>=-1/8. Normalize g_i=Qe_i/sqrt(7/8), so c=<g0,g1>=-1/7 and s=sqrt(1-c²)=4 sqrt(3)/7. Choose the indicated oriented frame (g0,v), v=(g1-c g0)/s, and define u_+=(g0+g1)/sqrt(2(1+c)), u_-=(g0-g1)/sqrt(2(1-c)). They are orthonormal. Roots/labels are indexed by the inherited admitted views, not by an extra ancestry assumption. Swapping the first two equal-weight labels exchanges g0 and g1, fixes u_+ and negates u_-. The read frame uses that label convention; a label-invariant absolute phase is not asserted.

Let P_i^W project in each W row to g_i, summed orthogonally across all vertices. Equivalently P_i^W=(8/7) Q Pi_i Q on W, where Pi_i is the actual edge-coordinate projection on label i. Let P_+,P_- be the analogous projections onto all u_+,u_- after Wold saturation. For every such wandering projection A, its unique Wold lift commuting with S and S* is sum_{n>=0} S^n A S*^n, a strong orthogonal sum (A extended by zero off W). It acts as the same operator A on each spectral fiber of H. In particular the lifted P0,P1 are orthogonal projections individually, commute with S,S*,K,H,J0, and do not commute with each other. On the active pair their overlap is fixed c; [P0,P1] has norm |c|s. They are derived global projections, NOT the original finite harmonic-sector P or an implemented physical detector. They are supported on Wold ladders and need not be accessible in any fixed finite sector.

## 2. A positive unmarked global coupling comparison

Use the equal sum of these two competing projections on their span, identity on the remaining W, and lift globally:

    B=P0+P1+I-P_+-P_-=I+(P_--P_+)/7,
    G=H B,
    V(t)=exp(-itG).

There is no chosen starting vertex in B; the same inherited label-exchange symmetric law acts in every row. The three rate subspaces are orthogonal with factors b+=6/7, b0=1, b-=8/7. Both H and G are conserved under V, G is positive, (6/7)H<=G<=(8/7)H, and ker G=0. On the real carrier its skew generator K B has the same polar J0 (because B is strictly positive and commutes K,H,J0). No new complex structure or independent gap. The time group uses a mathematical parameter, not an already demonstrated physical clock. The equal addition/P_rest law is chosen, not implied by the native rules. The equally covariant B=I is an explicit competing law.

On one active row in the frame (g0,v), B=I+c s X+c² Z, where X,Z have their ordinary two-coordinate matrices (Z g0=g0). Rate splitting in G is 2|c|E. Under V and a normalized spectral packet h(E)g0, the relative read R=|g0><v| lifted on the same row has initial expectation C_rel=0. Set theta=|c|Et, n_x=sign(c)s, n_z=|c|. The coefficients in this frame, before the common phase exp(-itE), are a=cos(theta)-i n_z sin(theta), b=-i n_x sin(theta). Consequently

    C_rel(t)= integral |h(E)|² [c s sin²(theta)-i n_x sin(theta) cos(theta)] dE,
    lim_|t|->infty C_rel(t)=c s/2=-2 sqrt(3)/49,
    lim ||P_v V(t)x||²=s²/2=24/49.

The limits use Riemann--Lebesgue on L¹ coefficients because the frequency is a nonzero constant times E. They hold for every normalized packet on that given channel, without selecting a lower-energy preparation. The new coherence is within a degenerate H fiber. It is not the previous across-band C_d. If x(E) is only the g1 channel in the same frame, its initial C_rel=c s and the same limiting read follows: both preparations have identical populations in u_+,u_-, differing by a sign in u_-.

For the actual ORIGINAL sibling edge e0, not a chosen packet, the current row contribution is sqrt(7/8) f0(E) g0. Here f0 is the earlier normalized Wold spectral profile. The residual is w0 S p, all of whose Wold coefficients lie in ancestor rows, orthogonal to the current W row. B acts separately by rows. The local-row lifted relative read R kills those other rows, so

    C_rel(e0,0)=0,
    lim C_rel(e0,t)=lim C_rel(e1,t)= -sqrt(3)/28,
    lim ||P_v V(t)e0||²=3/7.

The sign of this shared scalar is in the indicated read convention. It detects neither origin label uniquely nor an irreversible single event. Every exchange-invariant, energy-commuting read confined to this two-level row commutes with B: its matrix is diagonal in the +/- irreducible swap directions. It is constant; the above oriented relative read is not exchange-invariant. No spontaneous selection of an absolute phase under exact label symmetry has been shown.

## 3. What happened to the old across-band phase?

L_d translates energy by d and acts trivially on W. It commutes with B, but under V it receives three phase factors:

    C_d(V(t)x)= sum_b exp(-i d b t) C_d(x_b), x_b=P_b x.

For d>0 this is periodic with period 14 pi/d because b=6/7,1,8/7. A nonzero asymptotically constant old C_d is therefore impossible under this B (the distinct nonzero frequencies force all coefficients zero if a limit exists). If C_d=0 by support (e.g. lower-only for d=1) it remains zero; cancellation zeros may change. The new stable read is not a relabeling of CL-287's across-band result. It trades a genuinely new energy transfer for degenerate-channel coherence while preserving the original H.

## 4. The old fixed monotone effect survives this coupling

Keep M from [MONOTONE](../monotone_reference/MONOTONE.md), J the Fourier zero-extension isometry, p_x(s)=||Jx(s)||². Since B is constant on W in the chosen spectral representation, M respects its three subspaces. For each normalized x,

    F_x^G(t)=<V(t)x,M V(t)x>=sum_b integral_{-b t}^infinity p_{x_b}(s) ds,
    (F_x^G)'(t)=sum_b b p_{x_b}(-b t)>=0.

At least one x_b nonzero. Its compact-band Fourier integral cannot vanish on an interval; all b>0. Hence strict increase, limits 0 and 1, same M, no timed switching. For original edges the Wold row components at distinct ancestors are mutually orthogonal also after P_b. They have the same real f_n(E) and fixed phases (-i)^n, so each p_{x_b} is even. All original edges therefore still give F_e^G(0)=1/2. Their p0>=29/36 and the f0 bound from MONOTONE imply a common local derivative lower bound: for |t|<=7/8, all |bt|<=1, so weighted n=0 terms contribute at least (6/7)(29/36)/(8 pi²)=29/(336 pi²). Upper derivative <=8/(7 pi) from the same Cauchy--Schwarz estimate. No uniform slope at all times. This combines the fixed monotone order read and asymptotically stabilized degenerate reference under a single positive H-conserving comparison. Local access, autonomous selection and physical time remain open.
