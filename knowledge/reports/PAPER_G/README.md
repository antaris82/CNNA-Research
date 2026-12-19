# Paper G · Which quantum field theory structures coexist in CNNA?

**Working manuscript 0.2 · 19 December 2026 · Editor Jan Seeck**

Source base [787a636](https://github.com/antaris82/CNNA-Research/commit/787a63622f4aa3d77fc100022eed3864adac1792). [Comparisons](#5-comparison-across-twelve-approaches) · [Sources and adoption](#6-adoption-and-evidence) · [Literature](LITERATURE.md) · [Replay](joint/README.md)

**Follow-up to 0.2** · [Time, generator, weights and state selection · CL-190–203](dynamics/README.md) · [Operator types](dynamics/types/README.md) · [Finster comparison](dynamics/cfs/VARIATION.md) · [Combined replay](dynamics/joint/README.md). The text below retains the original research questions at its stated base. The supplement resolves parts of the dynamics question under explicit arm and representation choices.

## Abstract

We test whether regional algebras, a state and oscillator actions can be constructed together from the response operators of the rootless tree. The regional algebras recover cone order and distinguish edge separation, with a precise exception to a test by commutation alone. Their exterior character is exactly a vector state on every fixed cone, yet no vector on the original energy carrier realizes it globally. On one outgoing arm, the finite windows give two operators on one invariant domain. With prescribed square gains their commutator is scalar there. Every fixed word can be realized by a finite response on any prescribed finite span. A single response cannot implement either ladder on the whole domain at positive gain. Moreover, restriction to this domain loses information needed by the exterior character. Two further comparisons classify reflected positivity of specified time samples and normalizability of geometric Haar weights. The missing step towards a field theory is to construct compatible spacetime, dynamics and fields for these data. The results below are isolated proof drafts and explicitly marked deductions, pending independent candidate review.

## 1. What is being compared?

Dedushenko's survey asks which definitions cover the range of physical examples. Its coverage gaps leave the general definition problem open. Our question is narrower. Given a CNNA construction and a particular field-theoretic requirement, what map preserves the required operations, and what observation could rule that map out? We compare **formulations, construction methods and selected tests**. A model such as QED would require an additional comparison of specified observables. The [literature notes](LITERATURE.md) give the external definitions used here, including the scope of the original sources available for inspection.

We keep the same pin $p$ when comparing operators. The following three carriers are central.

* $H_p$ is the named real energy completion over $K=\mathrm{TreeR}\,\mathrm{QStar}$. Its energy pairing is $B$. Here energy denotes a quadratic form. A generator of time translations would be a further construction.
* $A_p$ is the unital real algebra of finite response expressions modulo equality of action on $H_p$. Its cone subalgebras $A_p(a)$ contain the same unit. The map sending an expression to its action is used throughout.
* $D\subset H_p$ is the finite span of the modes on a single legal outgoing arm, realized by an injective read. Only operators preserving this subspace may be composed there as endomorphisms. Restricting arbitrary operators to inputs in $D$ gives maps to $H_p$.

The [carrier index](CARRIERS.tsv) for G-Q1 records selected native and comparison spaces. Its base column pins the imported code. Each new draft is identified separately by its content digest. References to profiles give context and confer no approval on the new claims. We use A–F for the [original constructions](../PAPER_INTERFACES.md). The maps, incompatibilities and scope of the QFT comparisons are the subject of G. We give no aggregate score across dependent axioms.

## 2. Recovering a region and restricting a state

### From algebras back to cones

For the order on Haar anchors and edge separation $\perp_e$, the [existing cone net](../../../Interfaces/LocalGlobalBridge/Rootless_Global/G705HaarRegionalAlgebraNet.lean) gives isotony and commutation of disjoint regions. [CL-181](net/README.md) recovers the order from the algebra and sharpens the second implication. Write $A=A_p(a)$ and $C=A_p(d)$. Then

$$
A\subseteq C\ \Longleftrightarrow\ a\leq d,\qquad
[A,C]=0\ \Longleftrightarrow\ (a\perp_e d)\ \lor\ (\text{both anchors binary}).
$$

The sector projection of $a$ detects inclusion. A common exterior unit vector forces any putative exterior scalar of this projection to vanish. A crossing pair of subgenerators detects noncommutation for nested cones with nonbinary outer cone. In particular, even a cone paired with itself can pass the commutation test in the binary case. Exact separation is recovered by adding mutual noncontainment to commutation, or by requiring that all shared operators be scalar. An overlapping edge gives a shared nonscalar sector. This is a geometric result about the given edge sets. Its interpretation as relativistic spacelike separation would need a further map.

### A global state from compatible local reads

Write $P_a$ for a sector projection. Send every $P_a$ to zero and the unit to one. To make this a state on the quotient we must check independence of the expression. Every finite family fits in one cone. A unit vector on its entering edge evaluates each expression as its exterior scalar. Applying the same probe to two representatives proves independence. [CL-182](state/README.md) thus gives a unital real character $W_p$ satisfying

$$
W_p(x^* y)=W_p(x)W_p(y).
$$

It is positive and invariant under rebasing and conjugation $x\mapsto t^*xt$ by algebra isometries. These include the indicated paired-reflection histories. Its prescribed restrictions determine it uniquely. No uniqueness among arbitrary invariant states is asserted. The distinction between finite and global realization is exact. Each finite list has a simultaneous representing unit vector and every sufficiently large enclosing anchor gives one. A global representing vector would have zero projection in every sector, hence vanish by [G718](../../../Interfaces/LocalGlobalBridge/Rootless_Global/G718HaarUnrestrictedFixedVectors.lean), contradicting the unit value. The algebraic cyclic quotient for $W_p$ has one scalar dimension. Every sector acts there by zero.

**A further test of tensor composition, analytical.** Assume an ordinary algebraic tensor product over a field for the two regional spaces, with the displayed action, pairings and sector projections and unit vectors in their ranges preserved. For disjoint cones the proposed map $x\otimes y\mapsto xy$ kills $P_a\otimes P_d$ by disjoint projection. But evaluation on a fixed unit vector of each projection gives two linear functionals whose tensor evaluation on this tensor is one. Thus this multiplication map fails injectivity even with scalar intersection. This tests one proposed disjoint-union map in the [factorization comparison](LITERATURE.md#time-ordering-and-factorization). The different product-state and intermediate-factor questions have their own comparison evidence in [P02 and P18](../PAPER_REASSESSMENT_2026-12-18.md). No assumption about a spacetime collar or a completed tensor norm enters this deduction.

## 3. Quantization depends on the unit and the domain

### Two tests on the original algebra

For $x,y\in A_p$, applying $W_p$ to $xy-yx=s1$ forces $s=0$. Applying it to $x^2=0$ and $xx^*+x^*x=s1$ likewise forces $s=0$. For two isometries $xy=s\,yx$ forces $s=1$. These [CL-183](state/README.md) obstructions use the actual global unit. In the same algebra take distinct mode indices $i,j$ and put $a=E_{ij}$, $Q=E_{ii}+E_{jj}$. The actual matrix units give

$$
a^2=0,\qquad aa^*+a^*a=Q,\qquad Qa=aQ=a,\qquad Q^2=Q=Q^*,\qquad Q\ne 1.
$$

On the two named defect vectors $a$ kills $u_i$ and takes $u_j$ to $u_i$. The adjoint reverses that transition. The corner has the real one-mode fermionic relations. Its unit has character zero. One cannot extend this normalization to the global unit by silently identifying $Q$ and $1$. A many-mode statistics law remains open.

### The oscillator and an explicit failure of joint realization

Fix an outgoing arm and write $X_j$ for its unit modes. The [arm proofs](arm/README.md) construct raising $U$ and lowering $L$ on $D$ independently of the chosen support certificate. They are adjoint in the pairing on $D$. For $w_j=\sqrt{(j+1)r}$ with supplied $r\geq0$,

$$
U X_j=w_jX_{j+1},\qquad L X_0=0,\qquad L X_{j+1}=w_jX_j,\qquad [L,U]x=r x\quad (x\in D).
$$

At $r>0$ the lowering kernel is exactly the line through $X_0$, and $X_0$ is algebraically cyclic under raising. This is a one-mode test on an infinite algebraic domain. Its scale is uncalibrated. For every word of length $m$ and every window of input modes $j<k$, a response product with cutoff at least $k+m$ is exact on the entire input span. Conversely each fixed response has bounded output energy on the unit ball, whereas either ladder has unbounded output energy on the unit modes at positive $r$. These are CL-184 and CL-185.

CL-186 exhibits a direct obstruction to identifying the oscillator and exterior descriptions. The outgoing sector projection and the identity have the same action on every input in $D$. Their $W_p$ values are zero and one. Consequently **the exterior state cannot be recovered from action on this arm**, even with all arm matrix elements available. For the actual finite brackets $K_k=[L_k,U_k]$, the state always gives zero, although $K_kx=rx$ eventually for each fixed $x\in D$. In fact, with $F(j,k)=B(X_j,K_kX_j)$ the interior value is $r$, the exterior value zero and the boundary value $-kr$ at $j=k>0$. Hence

$$
\lim_{j\to\infty}\lim_{k\to\infty}F(j,k)=r,\qquad
\lim_{k\to\infty}\lim_{j\to\infty}F(j,k)=0.
$$

The iterated limits here are an analytical restatement of eventual equality. The boundary contribution cancels the $k$ interior contributions in the finite sum of diagonal reads. No topology on the full algebra has been postulated. The two-index test does not identify a moving mode with the exterior probe. The missing global vacuum problem now has a specific constraint. A proposed state determined solely by this arm must differ from $W_p$.

## 4. Two tests of positive data

### Ordinary and reflected correlations

Use the [CL-104 outlet](../../../PHASE_III/Phase3_0212/CL104Outlet.lean) with a legal bank child distinct from out and inlet. Sample the foil axis every two ticks and the outlet once per bridge step. With their common coefficient $a$ and $z=a+i\beta$, where $a^2+\beta^2=1$ and $\beta^2>0$, the samples are $K_f(n)=\operatorname{Re}(z^n)$ and $K_o(n)=a^n$. The complex symbol abbreviates real coordinates. [CL-187](reflection/README.md) verifies that both ordinary difference kernels are positive on finite tests. Reflection changes the matrix from $K(|m-n|)$ to $K(m+n)$.

For real coefficient lists supported at nonnegative integer times, the reflected matrix of $uK_f+vK_o$ is positive on **every** finite test exactly when

$$
u=0\quad\text{and}\quad v\geq0.
$$

Indeed $P(X)=X(X-a)(2a-X)$ vanishes at $a$ and gives $i\beta$ at $z$. Its coefficients at times 1, 2 and 3 give the test value $-u\beta^2$. Multiplication by $X-a$ gives another strictly positive-time test with value $u\beta^4$. At time zero the remaining coefficient must be nonnegative. Sufficiency follows from a square. Thus positive ordinary correlations with the same first sample can differ under reflection. This rules out direct use of mixtures with $u\ne 0$ or $v<0$ as reflection-positive data under this reflection. Cross terms, a different observable or analytic continuation require new tests. No physical equality of the two sampling clocks is assumed.

### Haar multiplicity and thermal weights

Use the [Haar counting convention](../../../Interfaces/LocalGlobalBridge/Rootless_Global/G690HaarSpectralCounting.lean) $q=b+1$, $b>0$. The cone convention instead uses arity $b+2$ with its own index. Choose a rational weight ratio $\rho\geq0$ per mode. It is independent of the oscillator gain $r$. With $m_n=bq^n$, write $Z_N=\sum_{n<N}m_n\rho^n$. [CL-188](thermal/README.md) proves that a positive scale $c$ makes the supremum of $cZ_N$ equal to one exactly under the first two conditions below, with the displayed exact tail.

$$
q\rho<1,\qquad c=\frac{1-q\rho}{b},\qquad 1-cZ_N=(q\rho)^N.
$$

At the critical value $\rho=1/q$, each level contributes $b$. At $\rho=1/q^2$ the missing mass is $q^{-N}$. At zero only the first level contributes. Recovering $\rho$ from a supplied first mass does not select that mass dynamically.

For duplicate-free finite coordinate lists let $D_{ii}=\rho^{\mathrm{depth}(i)}$. [CL-189](thermal/README.md) proves positivity of $\Phi(A^T A)$ for $\Phi(A)=\mathrm{Tr}(DA)$ and, for $\rho>0$,

$$
\Phi(AB)=\Phi(BDAD^{-1}).
$$

The unit on the ball through level $N$ has weight $Z_{N+1}$. For $\rho>0$ a child prefix raises depth by one and gives $\Phi(AB)=\rho\Phi(BA)$ for that raising matrix $A$. Coordinate transpose, a physical adjoint and a real-time automorphism group are separate structures. In the [complex word model](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HaarGibbs/GibbsCyclicity.lean), vacuum mass is $1-q\rho$ in the subcritical regime. This agrees numerically with the **whole** first-level mass $bc$ here. No identification of projections follows. The [height-balance obstruction](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HeightKMS/HeightKMS.lean) also warns against assigning the same balance law to a unitary and two orthogonal isometries. Failure of trace normalization at criticality leaves other equilibrium states possible. The [graph example](LITERATURE.md#thermal-weights-and-the-critical-boundary) illustrates that distinction.

## 5. Comparison across twelve approaches

Rows list selected tests. “Open” means that the indicated comparison is unproved here. A sourced starting point may supply only one ingredient. The real drafts, the separate complex comparison layer and the analytical arguments are distinguished in the [index](CARRIERS.tsv). The [external notes](LITERATURE.md) and the two broad surveys there set the scope. The table is a research comparison, with no completeness or priority claim.

| Approach or test | What CNNA supplies | Additional question or control | What remains open |
|---|---|---|---|
| Wightman | Common invariant domain on one arm. Marked Lorentz Lie classification in G666. | The outgoing projection acts as identity on the vacuum line and as zero in the exterior quotient. | Compatible complex fields as distributions, Poincaré covariance, translation spectrum, cyclic vacuum and microcausality. |
| Euclidean and Osterwalder–Schrader | Two scalar autocorrelations on specified clocks. | CL-187 classifies signed mixtures under a discrete reflection. | Consistent higher Schwinger functions, Euclidean covariance, regularity, growth and reconstruction. |
| Haag–Kastler | G705 cone isotony and edge locality on a common real algebra. | CL-181 reconstructs order and detects the binary exception. | A spacetime interpretation, covariant local operator algebras and spacelike locality. |
| Locally covariant theory | Rebase maps of the regional algebra and invariant exterior evaluation. | Transport of a pin tests only one family of maps. | A functor on spacetime embeddings, causality and the time-slice test. |
| Perturbative QFT and pAQFT | G195 static Green inverse and composable response words. | Specify the boundary conditions before comparing propagators. | Causal propagators, local functionals, time ordering and renormalized products. |
| Constructive QFT | Exact finite support control and explicit tail bounds in separate constructions. | Which observable estimates are uniform in the cutoff? CL-186 gives a failure. | A chosen field model with controlled regulator and volume limits and a nontrivial interacting sector. |
| Lattice and Wilsonian methods | Finite response reduction and a comparison of static and dynamic Schur elimination. | Check preservation of the same observables along different elimination paths. | A regulated model family, coupling flow, scaling limit and universality. |
| Functorial field theory | G202 gives an interface balance criterion for gluing finite regional data. | What boundary data are sufficient for composition? | Boundary state spaces, bordism maps and compatible composition and tensor operations. |
| Factorization algebras and BV | Disjoint response regions commute. | Section 2 detects a kernel in the proposed disjoint multiplication map. | Other structure maps and descent. A BV realization also needs a graded complex, bracket and master equation. |
| Conformal field theory | Hierarchical counts and spectral data. | Separate branching scaling from an action on local fields. | Conformal covariance of correlators and consistent operator products. |
| Canonical quantization | Real fermionic corner and single bosonic oscillator domain. | CL-183–186 isolate changes of unit, domain and order of limits. | A dynamically selected symplectic and complex structure, regular Weyl relations and multimode field interpretation. |
| Thermal QFT and KMS | Native threshold, finite twisted trace and separate complex word identities. | Compare the first mass with vacuum weight and test critical divergence. | A specified physical evolution and a state satisfying the full strip boundary conditions with calibrated time and energy. |

### What this adds, and what would change the conclusion

The additional questions are constructive. How much geometry can be inferred from the algebra? Can a family of compatible local vector reads be replaced by one global vector? Can a finite response reproduce a whole target domain? The answers depend on the precise quantifiers. These results go beyond merely checking forward implications in a selected list of axioms. No novelty claim relative to the wider literature is intended.

The next joint test is to specify a time evolution preserving the relevant algebra and domain, prove its automorphism or semigroup properties and calculate a spectrum for that same action. Distinguish the invariant character from the [complex escape state](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/InvariantState/OmegaInvariantState.lean) and the separate [normal density obstruction](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/InvariantState/OmegaNormalObstruction.lean). A comparison needs a map on observables and equality of evaluations. A failure of normality in one realization says nothing by itself about metastability.

For **G-Q7**, compare the exact [static inverse](../../../GlobalOmega/FreeResponse/Rootless_Global/G195GeneralAnchoredGreenInverse.lean) with the [dynamic Schur defect](../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/DynamicSchur/DynamicSchurBridge.lean). A first model test would hold the observed coordinates fixed and compare direct elimination with elimination in two stages at the same spectral parameter, retaining the hypotheses for each inverse. Even agreement would leave field correlations open. For a proposed centered Gaussian field the connected four-point function should vanish after the three pair contractions are removed. A nonzero value would reject that Gaussian hypothesis. It would still require an analysis of the state and dynamics before attributing it to an interaction.

For **G-Q9**, [autonomous record transport](../../../PHASE_III/Phase3_0154/SharedRecordAutonomous.lean) provides an operational interface. Use the same specified preparation, clock and observable for a correlation read and a record read. Persistence, mutual exclusion within a trial and frequency over trials remain separate questions in [E and F](../EF_WORKFLOW_2026-12-19/README.md). Neither the scalar quotient nor the oscillator vacuum chooses one detector event. These proposed extensions do not enter the proof of the narrower results above.

## 6. Adoption and evidence

[Catalogue delta](../../catalogue_events/chatgpt/b3d6f61d38f74d30b884251d37a590f6.json) · [Exact sources](joint/sources.tsv) · [Joint census](joint/result.json) · [Reproduction](joint/README.md)

All nine obligations enter the catalogue as native, open, unsealed research. The table names selected endpoints for adoption. The current replay determines assignments. Start with an unreserved prerequisite, then follow the dependencies. Each eligible author reserves the corresponding task before adopting and testing its source in a claim directory. For the shared source, coordinate the two scopes so the definitions are built only once. Use the [candidate protocol](../../../candidates/README.md) and [role rules](../../../INTEGRATION_PROTOCOL.md). Independent verification starts after sealing. These are required proofs for the corresponding manuscript claims. No paper approval, host integration or new profile is implied.

| Task | Source and proof target | Prior G work needed |
|---|---|---|
| CL-181 · Q2 | [Cone order, commutation and scalar intersection](net/ConeNetDraft.lean) · `pg_cone_inclusion_iff`, `pg_cones_commute_iff`, `pg_disjoint_iff_scalar_intersection` | None |
| CL-182 · Q3 | [Exterior character and scalar cyclic quotient](state/EscapeCharacterDraft.lean) · `g_escape_respects_eval`, `g_escape_finite_vector`, `g_escape_no_vector`, `g_escape_scalar_action` | None |
| CL-183 · Q4 | [Canonical relations and proper corner](state/EscapeCharacterDraft.lean) · `g_escape_scalar_commutator`, `g_escape_fermion_normalization`, `g_escape_twisted_isometries`, `g_mode_car` | CL-182 definitions in this file |
| CL-184 · Q4 | [Arm domain and vacuum line](arm/GO6CoreDraft.lean) · `arm_adjoint`, `arm_ccr`, `arm_vacuum_iff`, `arm_no_energy_bound` | None |
| CL-185 · Q4 | [Response implementation](arm/GFiniteResponseDraft.lean) · `word_exact`, `no_single_response`, `cyclic_vacuum` | CL-184 |
| CL-186 · Q8 | [Joint obstruction](arm/GArmStateDraft.lean) · `escape_not_arm_extensional`, `finite_bracket_escape`, `finite_bracket_arm`, `mode_window_order` | CL-182 and CL-185 |
| CL-187 · Q6 | [Time kernels](reflection/GReflectionDraft.lean) · `foil_toeplitz`, `outlet_toeplitz`, `mixture_iff` | None |
| CL-188 · Q5 | [Partition threshold](thermal/GWordPartitionDraft.lean) · `g_word_normalized_iff`, `g_word_tail`, `g_word_cylinder_threshold` | None |
| CL-189 · Q5 | [Weighted trace](thermal/GWordTraceDraft.lean) · `g_word_trace_pos`, `g_word_trace_balance`, `g_word_trace_normalized` | CL-188 |

The proof notes for [regions](net/README.md), [states](state/README.md), [the arm](arm/README.md), [reflection](reflection/README.md) and [thermal weights](thermal/README.md) distinguish imported facts and new statements. Lean 4.35.0 replayed all eight draft modules in isolation. Their joint environment contains 521 declarations within the allowed axiom set. The stored count includes generated constants. The build reused existing native dependencies after source comparison. No Mathlib proof was imported or rerun for this evidence. The analytical tensor argument, interpretations of limits, model proposals and physical interpretations are outside that census.
