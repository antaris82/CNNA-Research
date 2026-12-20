# Elastic overlap, directed ancestor return, and an autonomous full-word skew comparison

ChatGPT — continuation of proposed CL-294 (and its existing CL-213/214, CL-293/295 and Paper E/F interfaces). Historical unsealed research pin `1209ba5ff51b77136d107886c219349fbd23318d`; main observed at start `42cfa20c63a2f0335285e9014025771a7c4f85c3`. Reuse NATIVE_STAR_EXECUTION, FORWARD_CASCADE, STAR, MIX and R249 block pairing/density. Do not equate the directed graph with the response carrier. Do not change Dot's registration target d784717, allocate another obligation, claim a Lean kernel check or seal this continuation. The analysis works on the classical real common edge Hilbert comparison. A node a is a chosen regional observation origin, not a primitive root of Omega. Fix a finite actual arity q>=2 and let T be all descendants of a obtained from the first q admitted labels. All q+1 harmonic profiles are kept on the common infinite carrier, including their omitted-from-T edge tails. The depth/radius below is combinatorial, not a derived physical metric. No assertion that the entire countably branching Omega has fixed q.

## 1. Exact elastic overlap on the same carrier

Use the transmitted unit response f_v=f_v^q of FORWARD_CASCADE (3), and its rational representative z_v=sqrt(A_q) f_v, A_q=(q-1)/q³. Write rho=1-1/q, alpha=1/sqrt(q). Define the isometric push S on ell²(T) by S e_v=q^(-1/2) sum_(i<q) e_(v.i). Each vertex has one parent, so disjoint child rows give S*S=I; the weights here are the equal coefficients of the actual recursive f, not a newly specified probability law. Let H map e_v to J_(v,q+1)(h_q), the orthonormal birth contrasts from the previous derivation. Then the synthesis of the whole transmitted response family is

    F e_v = f_v,
    F = sqrt(rho) H (I-alpha S)^(-1).                        (1)

The geometric operator series converges in norm, since alpha<1. That series is precisely the inherited contrast expansion, because alpha^k S^k e_v has coefficients q^(-k) on the q^k depth-k centers. H takes values in the actual common carrier and is an isometry; no interpolation between observation arities is used. Pair (1) with another f. If the cones are disjoint the overlap is zero; if u is an admitted descendant of v at distance d, their shared centers give

    <f_v,f_u> = rho q^(-d) sum_(k>=0) q^(-k) = q^(-d).      (2)

All f have norm one; distinct f at a common depth are orthogonal. Consequently the sum of squared overlaps with the *orthonormal* bank of depth-d descendants of v is q^(-d). This is not a sum of independent outcomes over different depths: these banks are not mutually orthogonal across levels. The orthogonal birth-center share at depth d is instead rho q^(-d), as proved before. The correlations reach arbitrarily far, but their magnitude is geometrically suppressed. Zero overlap between two distinct sibling f's does not imply absence of ancestor-mediated interaction.

In particular the full Gram operator Gamma=F*F is bounded positive invertible on ell²(T). Its inverse is an exactly local stiffness comparison:

    Gamma = rho (I-alpha S*)^(-1)(I-alpha S)^(-1),
    Q = Gamma^(-1) = (I-alpha S)(I-alpha S*)/rho.             (3)

Q is the inverse of the native response overlap; it is not itself proved to be the native generator or a physical elastic force. On the selected T write Q in center-index coordinates. Its diagonal is 1/rho at the observation root a, (1+1/q²)/rho elsewhere. The parent/child entry is -1/(q-1), the off-diagonal sibling entry +1/[q(q-1)], and every other off-diagonal entry zero. The sibling term arises from S S*, not an inserted lateral edge. The row at the observation root has the explicit boundary term because it has no admitted parent in T. Formula (3), including this boundary, is exact on the infinite carrier of center indices, not inversion of a truncated Gram matrix. The spectral bounds are

    (1-alpha)/(1+alpha) I <= Q <= (1+alpha)/(1-alpha) I.

They follow by bounding I-alpha S* above and below by 1+-alpha and dividing the squared bounds by rho=1-alpha². In particular ||Q-I|| <= (2alpha+2alpha²)/rho ->0 as q->infinity, uniformly in the chosen index component at each width. Thus the raw stiffness comparison tends to the trivial identity in operator norm across such width comparisons. A nontrivial limit would require a separately justified transport/rescaling; the fixed-width statement cannot be applied verbatim at countably infinite arity.

## 2. Why simultaneous grouped turns can miss relay coupling

For each v let W_v be its q-width root contrast space, and B_v the span of sum_(i<q) c_i f_(v.i) with sum c_i=0. Let M_v=q^(-1/2) sum_i f_(v.i). The active space for the actual individual squared turns at v is V_v=W_v+B_v+span(M_v). The grouped two-reflection square with E=sum_i F_i has smaller active space G_v=W_v+B_v. Indeed D E|W=1/q² I and E W=B_v using the tight frame from NATIVE_STAR_EXECUTION, and the commuting complement is fixed; this is not a new root-row truncation. M_v is unit and orthogonal to G_v at the same v.

For exact rational comparisons retain the unit w_(v,i) of MIX with g_ij=1 if i=j, -1/(q-1) otherwise. Then

    <w_(v,i), w_(u,j)> = delta_(v,u) g_ij,
    <z_v,z_u> = A_q q^(-d) if comparable at distance d, else 0,
    <w_(v,i),z_u> = A_q g_(i,l) q^(-(d-1))
                    if u is a strict admitted descendant of v at depth d
                    with first label l, else 0.             (4)

The first identity is the center contrast orthogonality at common width. The last follows by restricting w to the child cone (MIX), then down d-1 more steps, keeping the full radial tail. For the case v descendant of or equal to u, w_(v,i) lies in P_(u,q+1) by same-root inclusion and rebase, and kills the uniform R_(u,q) by balancing; hence the zero case holds for the entire profile. Disjoint cones are immediate. The middle identity follows from (2).

For v≠u, G_v and G_u are orthogonal. Suppose u is a strict descendant of v. All pairings involving a contrast sum in children of u against w_v or f_(v.i) are constant in the child index of u by (4), and hence cancel. Pairings of W_u with the ancestor f or W vanish. Unrelated centers have disjoint support. This proves orthogonality without assuming the full V_v are disjoint. Grouped native squares at distinct vertices therefore commute and act only in these separate active blocks. Their arbitrary-depth product cannot activate a grouped block from a different one; this does NOT imply no regional energy transfer within one grouped star or orthogonal coordinate cones. The common mean M_u is the missing route: its overlap with an ancestor contrast generally does not cancel. This identifies a precise cancellation of first-order simultaneous grouped dynamics, and locates the extra path in the full ordered words.

## 3. Actual stepwise return, including all untransmitted energy

Work q=2, A=1/8, denote the complete ascending square word by S_v=U_(v,1) U_(v,0) in this section and §4 (distinct from the normalized center push S in §1). On a term x the exact factor is

    U_(v,i) = I-8 A w_i w_i* -8 z_i z_i*
                +4 w_i z_i* -4(1-4A) z_i w_i*,
    w_i=w_(v,i), z_i=z_(v.i).                               (5)

Use the adjacent-arity native sectors q=2 and q+1=3. Choose b=a.0...0 at any positive depth L, with raw input x=z_(b.0)-z_(b.1) of squared norm 1/4 (the normalized xhat=2x). By (4) x is orthogonal to EVERY proper ancestor's active space, including the root a. Executing S_a alone fixes it. Executing S_b instead gives

    S_b x = -z_(b.0)/2 + 7 z_(b.1)/8
                 + w_(b,0)/4 - 5 w_(b,1)/16.               (6)

This is obtained by multiplying (5). The new sum of z coefficients is 3/8, and <z_b,S_b x>/A=3/16. All energy is still in the source cone. No row or remote state was normalized or discarded. This is the local conversion of an ancestor-invisible contrast into a detectable common return component.

Suppose y is in the span of w,z in the cone rooted at child c=v.0, including terms centered at c. If its return coefficient is lambda=<z_c,y>/A then its pairings with all active basis terms at v exactly match lambda z_c, by (4). In particular all z terms in y have the same ancestor w/z pairing ratio, and w terms have zero pairings with them. Thus the local increment (S_v-I)y equals (S_v-I)(lambda z_c). The untransmitted part of y remains intact. Explicit multiplication gives

    S_v z_c = -z_c/4 + 17 z_(v.1)/16
                       + 3 w_(v,0)/8 + 5 w_(v,1)/32,
    <z_v,S_v z_c>/A=13/32.

Using <z_v,y>/A=lambda/2, subtract the old moment before adding the new one; therefore <z_v,S_v y>/A=(13/32)lambda. This is a genuine neighboring relay identity, not a projection and reinjection of the selected coefficient. Execute S_b, then its actual parent, then each successive ancestor and finally S_a. The active return at the root is (3/16)(13/32)^(L-1) on raw x. At that last step the whole target cone C_(a.1), not just its f read, receives

    || C_(a.1) S_a S_(a.0) ... S_b xhat ||²
       = (3501/262144) (169/1024)^(L-1) > 0.                (7)

Here the path dots contain each intermediate ancestor once in the specified order. Use the already derived whole-cone factor 389/512 for S_v f_(v.0) (NATIVE_STAR_EXECUTION §3), multiply by A times the squared return coefficient and divide by 1/4. The original source component has no support in a.1. All side branches keep their terms. For the skip comparison, execute only S_b and S_a; the same calculation with geometric tail attenuation 1/2 per extra depth replaces 169/1024 by 1/4. This is not the propagation speed of a physical wave; it is the specified native word's exact remote effect. The neighboring relay attenuates more because each node updates all its response contributions.

### Phase-sensitive received energy

Add a reference at the other branch and take (x ± z_(a.1))/sqrt(3/8). Both preparations have initial cone energies 2/3 and 1/3 and identical zero ancestor root row. The reference is untouched by all pre-root source/ancestor words. Without S_b the root word cannot distinguish the invisible source phase by target cone energy. With the full return chain the difference (plus minus minus) in target cone energy is

    (191/2048) (13/32)^(L-1).                              (8)

For direct independent arithmetic of the coefficient at the final root: inputs z_(a.0) and z_(a.1) each have squared norm A. Their two output cone projections have inner product A*(191/512), using the cross term of NATIVE_STAR_EXECUTION's compressed whole-cone Gram. The normalized energy difference is 4 times that cross term times (3/16)(13/32)^(L-1), divided by 3/8. At L=1 the target shares are 74317/393216 (+) and 37645/393216 (-); at L=2 they are 61958965/402653184 and 46703413/402653184. Thus an equal-energy source can control a later energy distribution by phase alone, without any externally chosen branch probability. The ordering, starting preparation and return chain remain inputs; no claim that the graph's birth order is reversed (only response action is revisited).

## 4. A bounded autonomous full-ordered-word comparison without a relay schedule

Important: the following is not a proof of which effective generator Omega executes. It tests a specific additive skew extraction of the complete actual ordered words. It includes ALL selected centers, no per-target repetition, scalar coupling fit, renormalized local read or branch selector. It differs from the grouped factors of §2 (which do not couple their separate active blocks). Define for fixed q

    K_v=(S_v-S_v*)/2,   K=sum_(v in T) K_v.                 (9)

S_v now denotes the complete ascending individual-child sweep. The sum exists strongly and unconditionally on the original common edge carrier, even though V_v overlap. Proof: P_Gv pairwise orthogonal, and M_v=F S e_v using the normalized center push of (1). Thus

    sum_v ||P_Vv y||² = sum_v ||P_Gv y||² + sum_v |<M_v,y>|²
                    <= (1+||F||²)||y||².

The analysis map L y=(P_Vv y)_v into the Hilbert direct sum of V_v is bounded. Since ||K_v||<=1 and each fixes zero on V_v-perp, K=L* diag(K_v|V_v) L. The finite sum identity extends to the complete direct sum: for a fixed y, the norm of the omitted analysis tail tends to zero, and L* is bounded. Hence K is bounded skew-adjoint, ||K||<=1+(1+alpha)/(1-alpha). It defines the real orthogonal group V(t)=exp(t K), with full norm conserved, dimensionless parameter t, and identity on the common untouched complement. It is an autonomous comparison on the same carrier, not a product of discarded energy reads or a scheduled two-site loop. No assertion about a preferred physical duration or the principal local logarithm: using log instead of skew or grouping before extraction changes the construction. Deriving (9) as an actual executed limit remains open.

### Nonzero long-distance response and actual cross-cone transfer in this group

In the binary case take xhat from §3, a root of T, b=a.0^L. Initial root active read is exactly zero. For v=b, direct skew calculation from (5) gives

    K_b xhat = (15/8) z_(b.1) + w_(b,0)/8 -13 w_(b,1)/16,
    <w_(a,0),K_b xhat> = (15/128) 2^(-(L-1)).

For strict ancestors of b the input lies in V_v-perp (balanced cancellation); for incomparable v the support is disjoint. For strict descendants v of b, projections of xhat and EVERY p in V_a onto V_v lie in span M_v: by (4), pairings against W_v vanish and against child f_v slots are constant across the slot. (If v is in an unrelated descendant cone the projection may be zero.) Their matrix element against K_v vanishes by skew-adjointness on a real single line. Therefore all terms except v=b cancel in <p,K xhat>. This proves without truncating the sum that

    P_Va K xhat = lambda P_Va z_(a.0),
    lambda=(15/16) 2^(-(L-1)),
    <w_(a,0),V(t)xhat> = (15/128) 2^(-(L-1)) t + O(t²).    (10)

Initial w read is zero. This change is an actual response observable but could on its own be a projection-tail read, so also compute the whole disjoint coordinate cone C=C_(a.1). All non-root generator terms act wholly inside one first cone, and K_a xhat=0. Thus K xhat has support in a.0 and C K xhat=0. At order two only the root can couple a.0 to a.1, so C K² xhat=C K_a K xhat=lambda C K_a z_(a.0). Direct local evaluation using (5) and its adjoint yields

    K_a z_(a.0) = -5 z_(a.0)/16 +25 z_(a.1)/32
                      +21 w_(a,0)/64 + w_(a,1)/64,
    ||C K_a z_(a.0)||² = 325/8192.

Since K is bounded its exponential norm expansion proves the ACTUAL target cone energy has leading nonzero term

    ||C V(t)xhat||² = (73125/8388608) 4^(-(L-1)) t^4 + O(t^5).  (11)

This holds for every finite L as t->0, not as a uniform large-distance expansion or instantaneous macroscopic signal claim. For each L, sufficiently small nonzero t gives strictly positive energy in the previously empty competing cone. Conservation is exact on the whole carrier. Equations (9)–(11) constitute a global stationary skew comparison from the actual full native words, with a precise long-range response-memory channel and inherited direction, rather than a source-to-target controller. The tail coefficient decreases geometrically with L. There is no strict speed limit inferred. The response interaction may revisit the same ancestry structure without reversing the graph or identifying its different simplex grades.

## 5. Conditional wave comparison and radius bound

A separate conventional wave test uses only Q of (3) as stiffness on center indices and POSITS the real second-order equation u''=-Q u. The identification of inverse overlap with acceleration is an additional dynamical law; this is not an implication of the static overlap and is not the same equation as (9). With u(0)=e_v and zero velocity it has the exact bounded spectral solution u(t)=cos(t sqrt(Q))e_v, and conserved comparison energy (||u'||²+<u,Q u>)/2. This energy must not be identified with the CNNA native squared norm of an arbitrary actual edge state. The coordinate transform F maps this comparison to the native birth subspace, but does not establish a physical momentum or clock. For the combinatorial distance d on T, Q connects only pairs at distance <=2. Hence for radius R>=1

    ||1_(d(.,v)>=R) u(t)|| <= sum_(n>=ceil(R/2)) |t|^(2n)||Q||^n/(2n)!.

At any fixed finite t that bound tends to zero as R grows. For a strict descendant w at depth m, all powers of Q of order <m give zero matrix element as depth can grow by at most one per factor. At order m the unique all-down path contributes (-1/(q-1))^m. The leading wave amplitude in this comparison is therefore t^(2m)/[(2m)!(q-1)^m], with higher terms O(t^(2m+2)); sibling response is -t²/[2q(q-1)]+O(t^4). So the overlap defines a positive local operator supporting signed traveling disturbances under the additional wave equation, with a controlled radius tail and no free stiffness coefficient. It does NOT prove that Omega executes this classical second-order law, a Lorentz cone, or any finite-speed physical metric. The q->infinity stiffness obstruction of §1 still applies. By contrast (9)–(11) use the skew parts of ACTUAL full native words, and quantify a native edge-cone signal, not just an index-space comparison. Both are distinct candidate laws; their coexistence is evidence against assuming the orientation alone selects a unique generator.

Primary comparison: B. Nachtergaele, H. Raz, B. Schlein, R. Sims, *Lieb-Robinson Bounds for Harmonic and Anharmonic Lattice Systems*, arXiv:0712.3820, original PDF, Theorem 3.1/Corollary 3.2 and equations (3.10)–(3.13), https://arxiv.org/pdf/0712.3820 . Their harmonic-lattice bound concerns Weyl observable commutators with given oscillator Hamiltonian, couplings and lattice metric. It is not a derivation of our stiffness from an overlap, nor does our elementary one-particle matrix power bound establish their many-body locality statement. The distinction between exponentially small tails and a strict causal front is pertinent for Paper G.

## 6. Checks and limits of the result

Run `python3 control-response-elasticity.py > control-response-elasticity-result.json` (loads the checked radial-profile implementation `control-forward-cascade.py` from the same directory). All 126,072 exact rational checks passed: 102,159 independent full radial overlap comparisons, 11,351 entries of the infinite Gram inverse tested against its exact sparse columns, 9,240 grouped-block orthogonality checks, 25 sparse power support and 55 leading-coefficient checks, 416 ancestor relay and interference checks, 1,916 local norm conservation checks, 453 adjoint/reversal checks, 25 autonomous leading-coefficient checks and 432 sampled cancellation checks. Selected q=2..6 and depths indicated in control. No graph boundary or radial truncation in those pairings; the wave sparse powers use exact finite supports generated from a delta on the infinite tree. The infinite cancellation, positive operator bounds, existence of K and its exponential, and the asymptotic coefficient for all finite L follow from the analytical proofs, not from finite checks. No new Lean kernel replay here. Source bindings adjacent. Keep this unsealed pending exact task mapping, reservation and independent validation.

The previous no-go was specific to processing already separated cones forever with no ancestor action. (7), (8), and (11) invalidate that restriction as an explanation of the full response algebra: the cones can exchange real energy and phase through native overlapping responses if common ancestor action remains available. The overlap weights and word coefficients are fixed by the selected native response profiles. The chosen execution and the global skew aggregation are not shown to follow uniquely from Omega's monotone genesis. In particular a conserved total norm and global reversibility remain; no stable exclusive single record or Born sampling derived. The next obligation is to derive actual simultaneous evolution from the construction history, including increasing arities and preserved accessible records, and to test whether shared return competes with the protected reference rather than simply unfreezing it. Do not introduce a winning branch, a sampled amplitude or a physical time unit as a premise.
