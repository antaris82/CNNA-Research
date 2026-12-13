# CL-14A Problem-oriented review 03 — Inverse geometry and boundary analysis

Base: 3.0206r ProblemReview02, host-integrated native 0206 source. Collection only. No mathematical Lean source changed, no fresh Lean run. Source and type/value hashes identify the evidence; keyword hits are not complete semantic reviews. No external novelty claim is established.

## P26 — Exact reconstruction is already stronger than a distance formula

G195/196 provide Green inverses on traces and quotient boundary data (including deduplication). G734 identifies anchored Green entries with common primitive path counts. G735–738 build the median, path-prefix condition, quotient of bounded terminal-depth codes, and intrinsic distances and adjacency. G740 proves image, unique matching, distance and adjacency, and unique marked isometry. G741 relates DtN equality to pairwise distances and yields a shared matrix of common counts on the label subtype. For a finite duplicate-free nonempty marked list with an anchor, the code (s,k) with 0<=k<=d(a,s) identifies (t,l) iff k=l<=G_a(s,t); distance is k+l-2 min(k,l,G_a(s,t)). Restrict the label type to members of the terminal list before applying G740. The chain recovers the connecting hull, not the full ambient tree, history, or a particular embedding. This packages existing theorems; no new native endpoint is required for the exact result.

Comparison: Gernandt & Rohleder, *A Calderón type inverse problem for tree graphs*, LAA 2022, doi:10.1016/j.laa.2022.03.018, arXiv:2002.03670v3, introduction, Theorem 3.4 and Example 4.1/4.2 excerpts inspected (https://arxiv.org/html/2002.03670). Their weighted case identifies the tree up to degree-two vertices from leaf DtN. Here unit primitive lengths supply the discrete subdivisions and arbitrary marked terminals determine their connecting hull. This is a more restricted constructive realization, not a stronger general weighted inverse theorem.

## P27 — New analytic corollary: exact integer recovery from noisy DtN

Let r>=1 be the number of nonanchor terminals, D>=1 a supplied upper bound on all their primitive distances from the anchor. Let A be the reduced (grounded) DtN matrix and G=A^{-1}, the anchored Green matrix from G734/G741. Hence 0<=G_ij<=D and G_ij are integers. Given measured Ahat=A+E with entrywise |E_ij|<=eps, use the induced maximum-row-sum matrix norm. ||GE||_infty <= r^2 D eps. If r^2 D eps<1 then I+GE is invertible by the geometric series and

    Ahat^{-1}-G = -(I+GE)^{-1} G E G.

Each entry of GEG is bounded by r^2 D^2 eps, by summing r^2 terms. Consequently

    max_ij |Ahat^{-1}_ij-G_ij| <= r^2 D^2 eps/(1-r^2 D eps).

The right side is strictly below 1/2 if eps < 1/[r^2 D (2D+1)]. Round each entry of the inverse to the unique nearest integer to recover G, then use G740/G741. For a rational measured matrix the entire finite inversion/rounding can be performed rationally; no unrestricted real rounding is assumed. The anchor row/column are fixed zero; the case r=0 is trivial and excluded from the formula. If A and A' are both valid reduced DtN matrices of unit-edge marked hulls with the same depth bound and |A-A'|_max < 1/(r^2 D^2), the identity G-G'=G(A'-A)G' gives entrywise difference <1. Integer entries force equality. Both are sufficient, not optimal, bounds; D is not derived from noisy data. No claim for unrestricted positive edge weights. Exact recovery is a finite analytic consequence; the generic inverse/noise endpoints are not located in the targeted search. CL-31.

## P28 — Four-point obstruction, not four-point polarization

G242 proves anchor-independent four-point polarization; G733 specializes the pairing to -2 times the Kronecker delta on primitive edges. Neither statement is Buneman's two-largest-sums condition. The 0107 report gives the separate analytic edge-split proof of that condition. It survives common positive rescaling and pointwise finite limits. For A01 the verified effective four-point sums are 88064/305, 79872/305, 79872/305. If every pair-distance changes by at most eps, each sum changes by at most 2eps. A unique maximum with gap 8192/305 cannot become tied unless 4eps>=8192/305. Therefore the sup-distance to any tree pseudometric on these labelled points is at least 2048/305 in the existing normalization. This is a lower bound, not a proved attainable optimum. Reuses prior A01 analytic coupling, not a new verification of that coupling. Comparison Buneman 1974 doi:10.1016/0095-8956(74)90047-1 (bibliographic record and excerpts inspected, full paper not read). CL-32 links CL-28 rather than duplicates it.

## P29 — Critical boundary evaluation and point capacity

G700/701 prove mean-free actual depth-n cylinder tests with value 1 on the chosen cylinder, minimal energy 1/n and an explicit depth below any positive target energy. G704 proves squared form norm <=2/n. Along any fixed ray, these functions are one at its prefix cylinder and tend to zero in form norm. In the compatible classical boundary realization point evaluation on cylinder functions is not continuous in form norm. If the classical regular Dirichlet form is established, the same test gives singleton 1-capacity zero (each function is one on a clopen neighborhood, norm bound tends to zero). This is not a claim about arbitrary L2 representatives, and is distinct from primitive vertex capacity. The 0136 host report already observes polar ends; do not claim new discovery. Native finite variational result is established. CL-33 packages its fixed-ray and capacity interpretation.

G696 also gives finite Green diagonal (q-1)n and off-diagonal (q-1)k-1, where k is common chronological prefix length, represented by a common suffix in the internal reversed word convention. G710 gives a variational dipole with attained energy. The chosen normalization r182Resistance grows by 2 under refinement of distinct addresses. Do not equate this boundary resistance to the primitive vertex distance or claim a finite resistance metric on all ends.

## P30 — Critical jump moment: exact summation

In the uniform q-sector, q>=2, let d(x,y)=q^{-k}, k common chronological prefix length. G602/G723 give density J_k=(q-1)(q^{2k+1}+1)/(q+1) for distinct cylinders. The mass of a shell of common prefix k about a fixed end is (q-1)q^{-k-1}. This is a density with respect to the uniform sector measure, not a matrix entry; the depth-N operator entry is q^{-N} times the negative density. G727 proves the exact scaled shell and lower bound. Multiply by d to get

    M_k=(q-1)^2/(q(q+1)) (q+q^{-2k}).

Geometric summation gives

    S_N=sum_{k=0}^{N-1} M_k
       = N (q-1)^2/(q+1) + q(q-1)/(q+1)^2 (1-q^{-2N}).

The remainder beyond linear growth is bounded and explicitly converges. Thus the first moment of the jump intensity diverges logarithmically in inverse spatial cutoff q^N. More generally the order-alpha shell is M_k q^{-(alpha-1)k}; for real alpha>=0, the moment is finite iff alpha>1, because M_k is bounded above and below by positive constants. These are moment integrals of the kernel, not moments of displacement of an already derived stochastic process. For q=1 the kernel vanishes, and the conclusion does not apply. CL-34.

Comparison: Bendikov, Grigor'yan, Pittet & Woess, *Isotropic Markov semigroups on ultra-metric spaces* (2014), arXiv:1304.6271v3, Section 2.2 spectral averaging, Section 3.3 eqs. (3.11)–(3.13) and Theorem 3.12 inspected (https://arxiv.org/html/1304.6271); Kigami 2010 *Dirichlet forms and associated heat kernels on the Cantor set induced by random walks on trees*, primary abstract inspected. General hierarchical jump/Dirichlet structure known; no novelty assertion about moment threshold. Our coefficient comes from the actual finite Haar Response density. Full proof of matching the native completion with this classical measure space remains an obligation.

## P31 — Existing energy-derived Markov semigroup restored

Direct follow-up search located Phase3_0137/RESEARCH_REVIEW/RESEARCH_REVIEW_ZORN_CUNTZ/RESEARCH_FINDINGS.md section 3 and the 0136 host review V2–V4. On classical L2 of the uniform q-end measure, set E_j to averaging over depth-j cylinders, E_0 the mean, H_n=range(E_{n+1}-E_n), lambda_n=(q-1)q^n, lambda_-1=0. The report already proves

    exp(-t Lambda) = sum_{j>=0}(exp(-t lambda_{j-1})-exp(-t lambda_j)) E_j, t>0.

Nonnegative weights sum to one, and telescoping gives the eigenvalue on each H_n. The series converges in operator norm for t>0. This is a positive, unital, symmetric, measure-preserving semigroup; mean-free L2 norm is exactly exp(-t(q-1)). t=0 via strong continuity. Detailed balance is not reversible invertibility. It is not derived as an autonomous reduced channel of the actual global interaction. Bendikov et al. Section 2.2 supplies the classical general averaging framework; the report's contribution is realization using native spectral rates. No new semigroup discovery.

G721 already builds (I+t Lambda)^{-1} as a bounded completed Haar multiplier with constant preservation, nonnegative multiplier and finite core inverse. A nonnegative spectral multiplier alone need not preserve pointwise positivity. The finite cylinder formula is a constructive route to that stronger property: let rho_0=1 and rho_{j+1}=(1+t lambda_j)^{-1}. On depth N,

    T_N = sum_{j=0}^{N-1}(rho_j-rho_{j+1})E_j + rho_N I.

The coefficients telescope to one and are nonnegative for rational t>=0; every E_j preserves pointwise positivity and constants. On H_k the multiplier is rho_{k+1}, so T_N is the exact finite implicit step. This is a finite rational analytic packaging, not a new Lean theorem. At t=0 the identity is included. CL-35.

Native Phase3_0092 gives the skew two-component wave generator with square -Lambda componentwise on the finite core, and exact Cayley norm identity. Phase3_0105 gives lambda_{n+1}=q lambda_n. The 0136 report observes the heat-time scaling e^{-t Lambda} sigma=sigma e^{-qt Lambda} on the mean-free graded shift with the stated intertwining. These are separate wave/heat/branching evolutions. Do not infer a physical clock, stochastic emergence or a dissipative law for global Response.

## P32 — Form domain strictly larger than operator domain

G460/461/462 establish relative graph closedness, density, form representation, unique form equation and uniform finite-cut budget. G465 proves an explicit binary witness in the tracked form domain but not the tracked operator graph domain. Its level coefficients are eps(n)=2^{-n}. Truncated weighted operator-image norm squared equals H exactly; the form-tail estimate is available from G464. This is a concrete witness, not merely a definition of unboundedness. No missing theorem for strict inclusion. Classical form theory has the analogous distinction D(Lambda) subset D(Lambda^{1/2}); comparison requires the actual representation. CL-36 concerns this bridge only.

## P33 — Dirichlet form versus resistance form

G494 provides the global real-sector energy lower/upper inequalities, exact LUB addition E+M and uniqueness under the selected Kirchhoff, convergent cut-energy and mean-square-null variation hypotheses. G713 supplies the finite-depth rate correction (1-q^{-d}) lambda_{k,d}=lambda_k where its denominator is nonzero. These are not unconditional existence of an arbitrary boundary trace or an unrestricted global resistance form.

In finite cylinder coordinates, the density matrix in G602 has negative off-diagonal J and vanishes on the constant vector (constant mode has rate zero). Thus the energy is 1/2 sum_{x,y} mu_x mu_y J(x,y)(f(x)-f(y))^2. A normal contraction C (1-Lipschitz and C(0)=0) satisfies E(Cf)<=E(f). The finite rational clamp is therefore Markovian. This identity and the positivity of the finite implicit step should be packaged using existing synth/analyze code, not by defining a different graph. CL-35. In the compatible classical Hilbert realization the spectral weighted domain is closed, cylinder functions are a form core and uniformly dense in continuous functions, giving regularity on the compact sector, but this needs the representation bridge. It is not a resistance form with bounded point evaluations on the end space (P29). CL-36. Bendikov et al. Section 3.3 is the exact classical point of comparison.

## Scope and next action

Eight profiles; hashes and all selected statements in ANCHORS.tsv. All are existing native host-exported declarations; analytic additions are labelled. Exact checks in EXACT_CHECKS.log are independent finite counterchecks, not kernel proofs. Six new obligations in cumulative Change List; mathematical implementation deferred. Search scope is recorded in SUMMARY.json and REUSE_SEARCH_LOG.md; Dot's queue was not provided. CL-10 and release validation remain open. No unqualified novelty claims; full literature review and independent adversarial review of P27, P30, P33 remain.
