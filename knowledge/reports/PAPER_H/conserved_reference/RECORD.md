# The conservation cost of a protected sibling record

Proposed CL-290; exact native edge inputs in the conditional GLOBAL_TIME representation. Read energy fractions as mathematical squared norms, without a Born or exclusive physical outcome interpretation.

## 1. Orthogonal original edges are not spectrally orthogonal

For siblings e_i,e_j (i!=j) and their common predecessor p, K e_i=S e_i-w_i p, K e_j=S e_j-w_j p. Their outgoing supports are disjoint and orthogonal to p. Thus

    <e_i,H² e_j>=<K e_i,K e_j>=w_i w_j>0.

In particular the first two original orthogonal sibling units have <e0,H² e1>=1/8. Orthogonality in the total norm does not imply orthogonality under every spectral read. This quantity is derived from the actual original edge family, not a stipulated pair of overlapping preparations.

Let U be a common isometric orthogonal writer preserving H (a unitary is enough; for an isometric non-surjection require U*H²U=H² separately). Let A0,A1 be orthogonal record projections reducing H, A0 A1=0. Assume exact recording A0 Ue0=Ue0, A1 Ue1=Ue1. Then <Ue0,H² Ue1>=0 since H² preserves the reducing ranges. Contradiction. This disallows exact images in distinct H-protected sectors even for an arbitrary energy-conserving global unitary, not merely finite native words. It is a same-carrier obstruction independent of CL-281's writer distinguishability for close inputs. Protection under a different generator G alone is NOT equivalent to protection under H; do not apply this theorem to all possible records or measurement models.

Quantitative version: take U orthogonal with delta=||[H,U]||, y_i=Ue_i, eps_i=||(I-A_i)y_i||². A=H²-2I satisfies ||A||<=2, and <e0,Ae1>=1/8 by orthogonality. Since A0,A1 reduce H, <A0 y0,A A1 y1>=0. Split the cross term into <(I-A0)y0,A y1>+<A0 y0,A (I-A1)y1>. The commutator error between the input and output cross terms is at most ||[H²,U]||<=4 delta. Hence

    1/8 <= 4 delta + 2(sqrt(eps_0)+sqrt(eps_1)).

At delta=0, if both errors are <=eps, eps>=1/1024. More generally max eps_i >= [max(0,1/8-4 delta)/4]². The bound is conservative, not a claim of sharpness. H-protected effective read can distinguish in part; a perfect orthogonal protected recording of these sibling units requires relaxing at least one premise. This is related to conservation limitations in WAY literature, but not a theorem about an assumed apparatus tensor product or Born-repeatable measurement.

## 2. A relational sign can nevertheless survive in the same energy and rate sector

Use global B of MULTIPLICITY. Let a be the sibling row and p the edge entering it. Put x0=e_{a,0}, x1=e_{a,1}. Their Wold representations are

    x0(E)= (sqrt(3/8) u_{a,+}+u_{a,-}/sqrt(2)) f0(E) + r(E),
    x1(E)= (sqrt(3/8) u_{a,+}-u_{a,-}/sqrt(2)) f0(E) + r(E).

The common residual r(E) is w0 S p in the spectral representation: each wandering component corresponds to a strict ancestor row, with the previously derived (-i)^n f_n(E) profile. This is exact because w0=w1 and u_{a,+},u_{a,-} are constructed solely from Qe_{a,i}. In particular all rows are different along the ancestor chain; r is orthogonal pointwise to the two current row directions. The original siblings are still globally orthogonal, notwithstanding c=-1/7 for normalized wandering components.

If the predecessor p has label k in {0,1} in its own row a', then its n=1 contribution to r in u_{a',-} is (-i) sigma_k f1(E)/4, where sigma_0=1, sigma_1=-1, f1=E f0. Both u_{a,-},u_{a',-} have exactly B-eigenvalue 8/7. The lifted partial isometry T=|u_{a,-}><u_{a',-}| (identity in E) commutes with H AND G. Thus the fixed self-adjoint quadrature D=i(T-T*) has norm 1 and

    <x0,T x0>=-i sigma_k [1/(4 sqrt(2))] integral_0^2 f0 f1 dE
               =-i sigma_k sqrt(2)/(3 pi),
    <x1,T x1>=-<x0,T x0>,
    <x0,D x0>= 2 sigma_k sqrt(2)/(3 pi),
    <x1,D x1>=-<x0,D x0>.

Here the complex pairing is linear in its second entry and the integral equals 8/(3 pi) from f0²=sqrt(4-E²)/pi. Exact sign distinction under V(t), independent of any orbit parameter. This is **pre-existing** relational phase information in the ancestor channel, not a newly created write. The D read is an explicit global two-ladder operator, not an implemented regional instrument. Eigenspaces of D reduce H and G; population is not one in a single eigenspace and the bound of §1 still applies. No extra system or external phase source is supplied. The actual choice to examine the corresponding ancestor ladder is an operational choice.

More generally, at depth n of the backward chain, r's coefficient on that row's u_- is nonzero iff the corresponding ancestor edge has label 0 or 1. Its scalar profile is (-i)^n f_n times a nonzero real factor including the product of known w's; f_n is not identically zero. A fixed energy multiplier of magnitude <=1 (e.g. sign of f0 f_n with a matching quadrature phase) in the matching ladder map gives a nonzero invariant distinction for ANY such ancestor. This is an existence deduction; a particular odd n has ∫f0 f_n=(2/pi) sin(n pi/2)(1/n+1/(n+2)); for even n>0 that simple unweighted integral is zero, so do not claim the unweighted read always works. No unverified assertion that every actual backward chain contains such a label is needed.

## 3. Exact boundary of joint-invariant discrimination for this symmetric law

For all bounded complex-linear A commuting with H, the flat representation makes A a decomposable operator A(E) (standard direct-integral commutant of multiplication by the coordinate). All three B projections are constant on W and eigenvalues distinct. If A also commutes with G=HB, then it commutes with B by density of ran H (or pointwise E>0). Thus A is block diagonal in the three B-eigenvalues. Conversely these B-block energy-commuting reads commute with both H and G.

The +/- current-row components in x0,x1 and their identical r imply that if r has no minus-channel component, x0 and x1 have the same expectations for EVERY such jointly invariant read. If r has a minus component, §2 gives a jointly invariant A separating the siblings. This iff criterion concerns the existence of mathematical separating reads, not perfect records. The same boundary holds for the limiting expectations of all bounded complex-linear energy-commuting A, even those not commuting with G: each off-diagonal B block contributes an integral of an L¹ pairing times exp(i(b-b')Et) which vanishes by Riemann--Lebesgue. Therefore the example genuinely connects common asymptotic reference with retention or loss of discriminating relational information depending on the ancestor channel, without irreversible global information destruction. Exact unitary distinguishability of x0,x1 is never lost. A joint record construction must not confuse coarse phase stabilization with event selection.
