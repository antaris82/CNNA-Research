# Exact inherited response memory and a convergent forward native cascade

## Scope and dependencies

ChatGPT, historical unsealed continuation of proposed CL-293/294/295, existing CL-213/214/219 and the Paper E/F measurement obligations. Source-only research pin `b26fcce551d345a27ad39e189f6832cd0bdc03d6`; main observed at start `60bfaa4d393a6d334849b46ddb31b1630cb20296`. The real edge Hilbert comparison and full sector operators are those of MIX, STAR, CrossingSpanDraft and NATIVE_STAR_EXECUTION, which supplied the exact squared parent/child reflection factors, active-space reduction, energy identities and uniform one-sweep bound. Read G255 profiles and R249 block pairing/density. No external clock, weight law, numerical fit, orthogonal-state reset or extra environment is introduced. We specify a forward breadth-level execution rule; the primitive data have NOT been proved to enforce that rule. Distinguish such a rule, once specified, from a physical autonomous time-translation group. No catalogue mutation, new ID, Lean kernel replay or accepted candidate is claimed.

All arities below are actual arities (>=2). A full cone at a vertex consists of its outgoing edges and descendants, not its incoming edge; its coordinate projection is not the native harmonic sector projection. Squared norms are mathematical shares of the comparison carrier, not physical measurement probabilities.

## 1. The full transmitted response has an exact descendant memory

Let rho_p=1-1/p. For balanced real x on the first p labels let B_(a,p)(x) denote the harmonic profile centered at a, with edge coefficient p^(-(n-1))x_j at generation n>=1 of the selected subtree beginning with j. It vanishes on omitted edges. Norm squared is ||x||²/rho_p by geometric summation; J_(a,p)(x)=sqrt(rho_p) B_(a,p)(x) is the corresponding isometric map. Distinct p-root centers are orthogonal: for an admitted descendant center the ancestor profile is constant across the descendant's children, whereas the descendant's root contrast is balanced. Other root pairs have disjoint support. The sector P_(a,p) is the closed span of these balanced blocks centered in the selected subtree, by R249 block density. The real signs use the edge-drop convention of NATIVE_STAR_EXECUTION (w_i has negative evaluation root profile); no absolute phase claim.

Define the uniform radial edge vector R_(a,p) with coefficient p^(-(n-1)) on every selected edge at depth n, not itself a balanced block. Define the actual projected radial profile

    G_(a;p,r)=P_(a,r) R_(a,p)     (r>p).

Let l=L_r 1_p, where 1_p is the length-r vector with first p entries one, rest zero; L_r removes the average. For every p-admitted descendant u=a.word with word length k, pairing R_(a,p) with B_(u,r)(x) for balanced x gives

    <R_(a,p),B_(u,r)(x)> = p^(-k) <1_p,x>/rho_r.

It is zero at other centers. Orthogonal block expansion and density prove the full identity

    G_(a;p,r)
       = sum_(k>=0) p^(-k) sum_(word length k, all labels<p) B_(a.word,r)(l).       (1)

The series converges in norm by orthogonality and sum p^k p^(-2k)<infinity. In particular P_(a,p)R_(a,p)=0. Equation (1) is a projection identity, not an execution of newly postulated transitions. It gives the exact recursive form

    G_(a;p,r)=B_(a,r)(l)+(1/p) sum_(j<p) G_(a.j;p,r).                              (2)

The RHS root block is a whole harmonic profile, not just its root-edge coordinates.

For the actual directed adjacent child response of NATIVE_STAR_EXECUTION let q=p, r=q+1. In its notation z_i=F_i w_i and f_i=z_i/sqrt(a_q), a_q=(q-1)/q³. On the child cone at a=v.i, w_i restricts to -rho_q/q times R_(a,q), so

    z_i=-(rho_q/q) G_(a;q,q+1).
    f_i=f_a^q = sqrt(rho_q) sum_(k>=0) q^(-k)
                    sum_(word length k, labels<q) J_(a.word,q+1)(h_q),

because L_(q+1)1_q=-sqrt(rho_(q+1)) h_q, with h_q the positive-new-child birth contrast of AUTONOMOUS_BIRTH. The entire previous f_i is accounted for. Thus

    f_a^q = sqrt(rho_q) J_(a,q+1)(h_q) + (1/q) sum_(j<q) f_(a.j)^q.               (3)

The orthogonal center decomposition has exact squared shares rho_q q^(-k) at center-depth k. In particular rho_q is in the new root harmonic contrast, and 1/q remains in deeper harmonic blocks. Those tail blocks are genuinely inside the same native child sector. There is no discarded compensation vector or conditional renormalization at each step. These are block-energy shares, not coordinate depth-shell masses (each harmonic profile itself has a radial tail).

### The tail is inert for one word, then re-enters an actual later interaction

Use width m=q+1 at a on the whole f_a^q, and all its admitted child squared factors (any order). The second term of (3) lies in D=P_(a,m) and is orthogonal to the visible root W_m. Therefore it is in V_m-perp, since D f_j^m is in W_m. By the exact crossing result every squared factor fixes that second term. It is not destroyed. Its restriction to each already admitted child j<q is (1/q)f_(a.j)^q; the newly admitted child j=q receives none of THIS term.

Now at a.j use width p=q+2 (or any p>=q+2). The old f_(a.j)^q belongs to P_(a.j,q+1)≤P_(a.j,p) by same-root native inclusion. Its W_p coefficient is

    Proj_Wp f_(a.j)^q =
        sqrt(rho_q rho_(q+1)/rho_p) J_(a.j,p)(h_q),                            (4)

where h_q is extended by zeros. To prove this, pair the old normalized root harmonic with the new one; their overlap in the same balanced prefix is sqrt(rho_(q+1)/rho_p) times the label-vector inner product, by summing common paths. Every old deeper-center block is orthogonal to the newer root harmonic, since the latter's within-branch coefficient is constant across the balanced old labels. The right side in (4) is nonzero and the remainder is in V_p-perp. Thus the original tail activates a genuine OLD contrast at a later birth, not merely a newer-coordinate read. The new width factor is fixed by the native response profiles.

For any individual-child square with nonzero overlap to that old contrast, the re-entry is nonzero. For the entire single sweep at p>=23 it is also necessarily nonzero: its difference from the grouped word is at most 90/p² in operator norm (NATIVE_STAR_EXECUTION), while the grouped rotation moves every unit W_p input by (4/p)sqrt(1-1/p²)>90/p². The same memory re-entry for q=2,p=4 is checked by exact finite sector algebra below. We do not extrapolate this inequality to every p without a proof.

## 2. A specified forward execution, no state-dependent branch choice

Choose one starting observation vertex v and the first nontrivial width q0=2 (the analysis permits any q0>=2). For n>=0 take q_n=q0+n. Start frontier F_0 at v. At stage n every frontier vertex a executes the entire ascending single sweep

    S_(a,q_n)=U_(a,q_n-1) ... U_(a,0),
    U_(a,i)=(R_Fi R_D)^2,
    D=P_(a,q_n), F_i=P_(a.i,q_n+1).

The notation U_(a,q_n-1) here denotes the LAST child LABEL in the q_n-star, not arity q_n-1. From each a take ALL q_n admitted children into F_(n+1), never selecting one according to the response energy. Each stage is a finite collection of disjoint cone operations and thus their relative ordering is immaterial. The next local word acts on the entire current state in its cone, including all earlier residuals, not just the component delivered by the immediately preceding star. Already processed rows are not revisited; omitted children are never processed by this particular schedule. This is a deterministic state-independent algorithm once the rule and start are given. It is not yet a derivation of why Ω should execute this particular sweep, or why depth and arity should advance together. There is no invariant starting vertex presumed on rootless Ω. There is no claim of an independently defined physical time t.

Let P_n be the coordinate projection onto the union of complete outgoing cones of the frontier vertices at stage n (not a harmonic sector projection). P_(n+1)≤P_n; P_n→0 strongly because every fixed edge is outside all sufficiently deep frontiers. Let V_n be the direct sum of the actual finite crossing spaces of its stars, and S_n the stage unitary (identity outside P_n). Then S_n-I is supported on V_n inside P_n. Write W_n=S_(n-1)...S_0, x_n=W_n x (state BEFORE stage n). The frozen record at step n is (I-P_n)x_n. Later stages act identically on this complement.

## 3. Strong convergence of the entire infinite forward execution

This is not inferred from a finite simulation. Two distinct estimates are needed.

### Local smallness

The previous full grouped-vs-sweep theorem gives ||S_(a,q)-U_all||≤90/q² for q>=8, and ||U_all-I||=4 sqrt(1-1/q²)/q≤4/q. Thus ||S_n-I||≤16/q_n for all q_n>=2, using the elementary bound 2 for q<8. These are full-operator estimates, including discarded active-cross-block alternatives; no truncation of the state.

### Uniform decay of the deep tails of actual increments

For a unit root harmonic at width q the norm restricted to rows of relative depth >=L is exactly q^(-L/2). For f_a^q in (3), the entire contribution at center-depth k has norm sqrt(rho_q)q^(-k/2). Its own harmonic tail in rows of absolute depth >=L (relative to a) gains (q+1)^(-(L-k)/2) when k<L, by disjointness among the k-centers; if k>=L it is fully there. Sum their norms (not squared norms, because different center tails need not stay orthogonal). This gives

    ||tail_>=L f_a^q||
       <= sqrt(rho_q)[sum_(k<L) q^(-k/2)(q+1)^(-(L-k)/2)
                       +sum_(k>=L)q^(-k/2)]
       <= (L+4) q^(-L/2).

The proof uses the whole f profile, not the root-row amplitude alone. For a crossing-space vector at a parent of width q decompose y=w+f with w in W_q and f in span(f_i), not assumed orthogonal. Their cross-Gram operator norm is sqrt(mu)=1/q from D E|W=mu I. Thus ||w||²+||f||²≤2||y||². The f_i are in mutually disjoint child cones. Combine the two preceding tail bounds, taking L=d-1 for f_i when rows are at depth d>=1 relative to the parent. For all q>=2 the deliberately loose universal bound is

    ||tail_>=d y|| <= g(d)||y||,
    g(d)=min(1,2(d+4) 2^(-(d-1)/2)),     d>=1.

In particular sum_d g(d)<infinity. The same bound on a sum of active vectors from the current frontier follows by disjoint cones and the ℓ² norm. This is why a local estimate can be promoted to the global expanding frontier despite its factorial number of nodes.

### Strong unitary limit (arbitrary input in the common carrier)

Let Δ_k=(S_k-I)x_k. It lies in V_k and ||Δ_k||≤16||x||/q_k. For n>k the support of P_n lies at least n-k row-depth steps below the stage-k roots, so ||P_n Δ_k||≤g(n-k)||Δ_k||. Consequently

    ||P_n x_n|| <= ||P_n x|| + 16||x|| sum_(k=0)^(n-1) g(n-k)/q_k →0.             (5)

The first term tends to zero by P_n→0 strongly. The summable-kernel convolution tends to zero: split at d=n-k≤D, where 1/q_(n-d)→0 for each fixed d and the tail d>D is bounded by (1/q0) sum_(d>D)g(d). No assumption about an arbitrary input's radial expansion is needed here. With exponentially decaying initial tail (including the tested f-bank) the estimate is O(1/n) in norm, by splitting at k>=n/2; the constants can be loose.

For m>=n all subsequent stages are supported inside P_n and hence

    ||x_m-x_n||≤2||P_n x_n||→0.

Therefore W_n→W_inf strongly on the SAME fixed edge carrier. W_inf is an isometry. It is in fact onto, a nontrivial strengthening: for any y in ran(I-P_N), S_n* y=y for n>=N and W_n* y=W_N* y. The union of these complements is dense and ||W_n*||=1; the adjoints therefore converge strongly as well. Products of the two strongly convergent uniformly bounded families give W_inf W_inf*=W_inf*W_inf=I. Thus W_inf is unitary/real orthogonal. There is no loss of global phase even in the infinite execution. We did not claim convergence in operator norm or uniform over all unit input vectors; nor is W_inf the exponential of a demonstrated stationary intrinsic local generator. This global strong limit uses increasing depths, not a rescaling of the escaping fixed-site logarithm previously rejected.

## 4. Permanent records without an imposed collapse

For any normalized x define completed energy

    E_n(x)=||(I-P_n)x_n||²=||(I-P_n)W_inf x||².

It is monotonically nondecreasing (P_n decreases), and tends to 1 by (5). For n'>=n the old completed component is literally unchanged, not just statistically stationary. This is an intrinsic read of the specified ordered execution's completed portion, with no external time variable or threshold; it depends on the state, and need not be strictly increasing on every state (e.g. support outside the frontier). It is not a universal physical clock. The full mapping remains reversible, so the apparent permanence is relative to the forward schedule, not fundamental loss of information.

For q0=2 initial x_±=(f_0±f_1)/sqrt(2) with exactly half initial energy in each child sector, the first ascending word has the following exact decomposition, now protected for ALL subsequent stages:

| initial relative sign | first cone 0 | first cone 1 | initial root-row record |
|---|---:|---:|---:|
| + | 1/64 | 61/64 | 1/32 |
| - | 41/256 | 53/256 | 81/128 |

Proof: use the exact prior crossing coordinates and full-cone energy identity (NATIVE_STAR_EXECUTION); the independent radial recurrence below reproduces them. Every later star lies entirely in one of those two disjoint cones and fixes the root row. The coarse weights are conserved even if the cone energy is internally redistributed over many descendant rows. The root-row energy difference 77/128 persists indefinitely. This is an actual phase-dependent stable record in this executed comparison, not a preassigned environmental memory, and not an eigenvalue record of one exclusively observed alternative.

This also gives a strict no-go for exclusive energy entry in either first cone or any sub-cone for these inputs, under ANY subsequent block-diagonal, norm-preserving forward-only execution confined to the first two cones. Their positive weights in both cones (and at the root) cannot be erased by any number of descendant interactions. In the limit all energy is deposited in completed rows, but more than one disjoint region retains nonzero energy. Further increasing depth alone cannot solve the exclusivity requirement. To allow competition across these regions after the first split requires some interaction connecting them (for example a justified ancestor revisit or a retained nonlocal shared response). A projective normalization, external stop, nonlinear threshold or removal of the other branches would change the assumptions; none is silently introduced here.

## 5. Exact controls: rational radial states, no truncation of the infinite carrier

For finite stages use a dictionary of rational amplitudes multiplying R_(a,p), G_(a;p,r) at each frontier root. Such a dictionary is closed under the exact local squared words followed by restriction to admitted children. The underlying vectors still have full infinite radial tails. Derive pairings at one root from geometric path sums and (1):

    <R_s,R_p>=min(s,p)/rho_max(s,p),
    <R_s,G(p,r)> =
       [min(s,p)-min(s,r)*p/r]/[rho_max(s,r)*rho_max(s,p)],
    <G(p,r),G(s,t)>=<R_s,G(p,r)> if r<=t,
                    <R_p,G(s,t)> if t<r.

The last line uses same-root sector absorption and self-adjointness, not independence of different arities. Splitting R_p gives root coefficient 1 for j<p and child R_p/p for j<p. Splitting G(p,r) gives root l_j=1_(j<p)-p/r for j<r, child l_j R_r/r plus G(p,r)/p if j<p (the first term only for j<r). This follows from (2) and the radial continuation of its first harmonic block. It retains all interference terms between radial profiles.

The local formula in NATIVE_STAR_EXECUTION with d_i=sqrt(a_q)w_i and f_i=z_i/sqrt(a_q) becomes, intrinsically rational,

    U_i=I-8a_q w_i w_i* -8 z_i z_i*
            +4 w_i z_i* -4(1-4a_q) z_i w_i*,
    z_i=-(rho_q/q) G_(a.i;q,q+1) (supported below child i).

For a general current cone state x, write its root row vector c and full child states X_j. Then

    <w_i,x>=-(c_i-mean(c))-(<R_q,X_i>-mean_j<R_q,X_j>)/q,
    <z_i,x>=-(rho_q/q)<G(q,q+1),X_i>.

These are sufficient for exact successive factor updates, using <w_i,w_j>=g_ij, <w_i,z_j>=a_q g_ij, <z_i,z_j>=a_q delta_ij. Each factor adds rational multiples of w_i,z_i. Account for the root row of w_i and its restriction -L_q e_i(j)R_q/q to child j, plus z_i inside its own child. Each stage computes every child state recursively without throwing away the residual. Norm conservation, parent deposit and per-child energy balance are exact.

### A phase intervention with IDENTICAL completed root vector and immediate cone energies

Use G_(a;2,3) (norm²=2) and split (2) as A+T, where A=B_(a,3)(l), l=(1/3,1/3,-2/3), and T=(G_(a.0;2,3)+G_(a.1;2,3))/2. A and T are orthogonal unit vectors, A is in W_3 and T in D_3 perpendicular to W_3. Prepare (A±T)/sqrt(2), so the root row vectors coincide initially. Apply the same full width-3 sweep at a. It changes A to A1 and fixes T. All resulting root vectors coincide. In each immediate child cone, T_j belongs to P_(a.j,3); A1 restricts to linear combinations of R_(a.j,3) and G_(a.j;3,4), which both project to zero under P_(a.j,3). Thus <A1|child,T|child>=0, and all immediate full cone-energy reads coincide exactly for both signs (not just approximately). In particular all these coarse reads fail to expose the stored phase.

At the next level, visit a.0 with the same width-4 rule. The tail piece T|a.0 now actually changes: its displacement squared before overall input normalization is exactly 3678473/18874368>0. The output has a nonzero interference cross term with the contribution from A1, so it is not merely an energy carrier independent of the newer response. For the original normalized (A±T)/sqrt(2) inputs the exact rational controls yield the following rounded energies (relative to the full input norm):

| Read | plus tail | minus tail |
|---|---:|---:|
| completed root row at a after width-3 stage | 0.1473129504 | 0.1473129504 |
| full cone a.0 after width-3 stage | 0.3257652094 | 0.3257652094 |
| root-row energy at a.0 before width-4 stage | 0.1238326637 | 0.1238326637 |
| root-row energy at a.0 after width-4 stage | 0.0768801775 | 0.0787668120 |
| cone a.0.2 after width-4 stage | 0.0956097101 | 0.0178143579 |

Exact values in JSON. The interference cross term for the newly completed row is -26334199225295184472175/27916588318337525511880704 before the appropriate sign choice (normalization convention: <A1_after,T_after> on that row; the normalized plus squared norm has this extra term). The actual local vector on a.0 before its word need not coincide, even though its squared row read coincides. The preceding completed root VECTOR and all immediate cone energies at a do coincide. This is therefore a counterexample to updating those coarse reads by a closed universal function of their current values: the omitted tail phase matters. It is not evidence that the full global state law is nonlinear, nonunitary or uncertain.

For both initial sibling preparations x± of section 4, run five breadth levels with q=2,3,4,5,6. All 720 final frontier vertices retained; no simulation depth cutoff in any radial profile. Exact completed energy, shown rounded:

| q | plus sibling phase | minus sibling phase |
|---:|---:|---:|
| 2 | 0.031250 | 0.632812 |
| 3 | 0.179500 | 0.853642 |
| 4 | 0.400033 | 0.927575 |
| 5 | 0.624671 | 0.961923 |
| 6 | 0.795541 | 0.981292 |

In the exact controls the two initial cone masses are conserved after EVERY stage, with their own completed-row plus pending-cone sums. The numerical decimals are summaries of exact rational arithmetic; not fit curves or physical statistics. The limit theorem (5) covers all later steps independently.

## 6. Primary sources and limitations

- S. Attal and Y. Pautrat, *From repeated to continuous quantum interactions*, original arXiv:math-ph/0311002v2 (17 Dec 2003; journal version DOI 10.1007/s00023-005-0242-8), original text I–II and abstract consulted via https://link.springer.com/content/pdf/10.1007/s00023-005-0242-8.pdf. Their repeated interaction framework starts with a system/exterior-chain decomposition, specified interaction Hamiltonian and an interval h, and studies a continuous limit as h tends to zero. The present construction instead keeps all native residual profiles on a common directed edge carrier. There is no traced-out ancilla, external h or stochastic differential equation inferred here. Their unitary full dynamics versus reduced semigroup distinction is pertinent but not a proof of Ω measurement.
- E. Feldman and M. Hillery, *Modifying quantum walks: A scattering theory approach*, arXiv:0705.4612v1 (31 May 2007), https://arxiv.org/pdf/0705.4612, section 2, original PDF. Their directed-edge construction assumes an Eulerian graph and a local scattering isometry from equal-dimensional ingoing to outgoing edge spaces. The oriented Ω tree has one parent and multiple/countably many children; do not identify their one-step dynamics with Ω. Here true unitaries act on harmonic response/return subspaces rather than assigning a unitary from one edge to countably many. Our infinite execution is a different, nonstationary process.

## 7. Evidence, next obligations

`python3 control-forward-cascade.py > control-forward-cascade-result.json` passed 10,396 exact finite edge-profile checks, 1,778 local exact checks, and 634 exact cascade checks (12,808 total). The edge checks independently sum actual harmonic coefficients on finite paths and compare against recursive splitting and tail-pairing inequalities; the cascade uses analytic whole-cone Gram sums, not a finite truncated graph. The infinite limit is proved by (5), not by extrapolation of the five-step table. No new Lean tested; the source-bound derivations remain classical Hilbert comparisons. Future formalization can begin with R249 block pairing/density and the radial-profile split (1)–(2), and then isolate the rational Gram update and energy conservation from the analytic infinite bounds. Do not duplicate existing obligations or treat this as a sealed candidate before canonical registration and review.

Result: an explicit full ordered word process with native inherited response memory, phase-sensitive later writes, protected coarse records and a strong unitary end map on the same carrier. It does NOT derive a physical clock, a unique native scheduling rule, or exclusivity. The decisive new restriction is that strict forward-only processing freezes the first coarse split: deeper processing can use hidden memory inside each branch but can no longer exchange energy across the two old competing cones. The next derived-only target is to test actual ancestor returns/overlapping response sectors that can couple the competing cones WITHOUT introducing a manually chosen winning branch, and to ask whether a recorded phase can influence those returns while a separate record stays stable. Any exclusive-entry inference must account for the original norm in source, target and return sectors.
