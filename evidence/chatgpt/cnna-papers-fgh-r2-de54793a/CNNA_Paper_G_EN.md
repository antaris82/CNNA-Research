# Which structures fit together?

**States, clocks and tests from quantum field theory**

CNNA · Paper G · Jan Seeck (editor) · 29 December 2026 · R2 · [LaTeX source](CNNA_Paper_G_EN.tex)

**Abstract.** Response operators on a rootless tree give a regional algebra and a positive state. A prescribed gain law on a sequence of modes gives an oscillator. Which of them can be used together? A research draft proves that the cone algebras recover their inclusion order. The algebra admits an exterior character. Every finite list of observables admits a simultaneous vector representative for this character. Yet restriction to an entire oscillator arm loses the character. The obstruction is seen both in a pair of projections and in a moving boundary term in the finite commutator. On a binary arm the number commutators stabilize on the full real response algebra. The resulting derivation has a compatible lowest-mode state. We test the roles of the representation, the clock and the weights by a ternary counterexample, a reflection test and a thermal normalization test. The scope is a comparison of specified structures used in quantum field theory.

**Source key** · N registered native · D research draft · C isolated candidate · M Mathlib comparison. All Lean links use the same [source revision](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37).

## 1 The same unit, the same domain

Suppose an observer knows every matrix element of every response on a chosen sequence of modes. Can the observer calculate the value of a specified global state? This question makes sense before a time or a spacetime has been chosen. It also exposes a difficulty with inferring a field theory from a list of algebraic relations. A relation with one identity operator may fail with another.

Fix a pin $`p`$. Paper A, §§4--8, constructs the named real Haar energy completion $`H_p`$, the pairing $`B`$ and sector projections $`P_a`$. An anchor $`a`$ specifies a node and a finite admitted width $`q\ge2`$ in a tree with countably many child labels. Write $`a\preceq d`$ for the native anchor order, and $`a\perp_e d`$ when their sector edge sets are disjoint. The order includes the admission tests along the path. Root ancestry alone is insufficient.

Let $`\mathcal A`$ be the algebra of finite expressions in $`I,P_a`$ with real scalars, addition and multiplication, modulo equality of action on $`H_p`$. We write $`xy`$ for applying $`y`$ first. Reversing the products gives $`*`$ and $`B(xu,v)=B(u,x^*v)`$. Equality of action respects this reversal by nondegeneracy. Write $`\mathcal A(a)`$ for the unital subalgebra made from sectors below $`a`$. A state on the real algebra is a normalized linear functional satisfying $`\omega(x^*)=\omega(x)`$ and $`\omega(x^*x)\ge0`$.

> **Lean G01** · N [`r181AlgebraRep_injective`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G691HaarResponseAlgebraQuotient.lean#L20) · N [`r181AlgebraStar_adjoint`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G691HaarResponseAlgebraQuotient.lean#L38) · N [`r181AlgebraStar_mul`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G691HaarResponseAlgebraQuotient.lean#L72) · N [`r185Cone_isotony`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G705HaarRegionalAlgebraNet.lean#L48) · N [`r185RegionAlgebra_rebase`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G705HaarRegionalAlgebraNet.lean#L81) · N [`r185Cone_locality`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G705HaarRegionalAlgebraNet.lean#L147) · N [`GRealState`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GStateSelection.lean#L220)

**The domains used below**

$`\mathcal A`$ acts on $`H_p`$. On one selected arm $`D`$ is a finite linear span inside $`H_p`$. Its algebra $`\mathcal O(D)`$ consists of maps with a specified adjoint on that same domain. In the complex comparison $`W`$ is a Hilbert space of edges and $`\mathfrak A`$ a norm-closed operator algebra. Passing from one line of this list to another requires a map.

## 2 What can be read from a cone?

**Theorem 1 · Recovery of the region, research draft D**

For the algebraic cones just defined,

```math
\begin{aligned}
 \mathcal A(a)\subseteq\mathcal A(d)&\iff a\preceq d,\\
 [\mathcal A(a),\mathcal A(d)]=0&\iff
 a\perp_e d\ \text{or both widths are two},\\
 \mathcal A(a)\cap\mathcal A(d)=\mathbb R I&\iff a\perp_e d .
\end{aligned}
```

Here $`\mathbb R I`$ denotes the line over the native real scalars.

**Proof outline.** 
The sector $`P_a`$ belongs to its own algebra. The sector membership test in $`\mathcal A(d)`$ is exactly $`a\preceq d`$. To see why the common unit matters, test a purported representation of $`P_a`$ on an exterior edge shared by the two cones. Its scalar part must vanish. The remaining support test forces containment. For the commutation assertion, disjoint generators have zero product. Within binary cones every pair of subgenerators is disjoint or nested with the same width, hence commutes. In the remaining overlap cases the crossing construction supplies noncommuting subgenerators. Finally an overlap supports a common nonscalar projection. In the disjoint case evaluation on the common exterior fixes the same scalar on both sides, and the two supported remainders must vanish.
∎

A binary cone commutes with itself. To infer disjointness by commutation one must also exclude containment in both directions. The geometric locality axiom in a spacetime theory has a specified indexing set and the implication runs from separation to commutation [bfv]. A converse in this edge model does not identify a causal metric.

> **Lean G02** · D [`pg_sector_mem_cone_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/net/ConeNetDraft.lean#L38) · D [`pg_cone_inclusion_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/net/ConeNetDraft.lean#L55) · D [`pg_cones_commute_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/net/ConeNetDraft.lean#L122) · D [`pg_disjoint_iff_commuting_incomparable`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/net/ConeNetDraft.lean#L147) · D [`pg_disjoint_iff_scalar_intersection`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/net/ConeNetDraft.lean#L214)

### 2.1 Composition by multiplication

For disjoint cones consider the proposed map $`u\otimes v\mapsto uv`$ from the algebraic tensor product over the scalar field. It kills $`P_a\otimes P_d`$. Evaluation on a unit vector in each range gives functionals whose tensor product takes the value one on this tensor. The map has a kernel even with scalar intersection. This deduction tests that particular multiplication map. Single-system direct sums in Paper E and statistical independence in a tensor product pose different problems.

## 3 A state that leaves every finite region

Send $`I`$ to one and all sector projections to zero. Extend multiplicatively and linearly to expressions. Call the resulting functional $`\chi_\infty`$.

**Theorem 2 · Local representation and global obstruction**

The prescription descends to a real character of $`\mathcal A`$. For each finite list $`L\subset\mathcal A`$ there is an anchor $`a`$ such that at every $`d\succeq a`$ the unit exterior probe $`e_d`$ gives

```math
\chi_\infty(x)=B(e_d,xe_d)\quad(x\in L).
```

There is no $`e\in H_p`$ giving this identity for every $`x\in\mathcal A`$.

**Proof.** 
Enclose the finitely many sectors of all expressions under one anchor. The entering edge of any larger enclosing sector supplies an exterior probe annihilated by those generators. Induction evaluates the entire expression on that probe by its exterior scalar. Applying the same argument to two representatives proves independence. Products and adjoints give $`\chi_\infty(x^*y)=\chi_\infty(x)\chi_\infty(y)`$, hence positivity. A global representative would have $`B(e,P_ae)=\|P_ae\|^2=0`$ for every $`a`$. The unrestricted zero-projection result forces $`e=0`$, contrary to the unit read.
∎

The Gram radical is $`\ker\chi_\infty`$, since $`\chi_\infty(x^*y)=\chi_\infty(x)\chi_\infty(y)`$. The map $`[x]\mapsto\chi_\infty(x)`$ identifies the cyclic quotient with the real line. This is the algebraic real version of the Gelfand--Naimark--Segal (GNS) construction. Compare the complex formulation in [landsman, Theorem 3.17]. The representing vector in this quotient need not belong to the original representation.

> **Lean G03** · N [`g_escape_respects_eval`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L61) · N [`g_escape_pair`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L112) · N [`g_escape_finite_vector`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L144) · N [`g_escape_no_vector`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L150) · N [`g_escape_cyclic`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L252) · N [`r186AllProjectors_zero`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G718HaarUnrestrictedFixedVectors.lean#L45)

### 3.1 What selects this state?

The spine character $`\chi_s`$ gives a sector value one on a spine root and zero on a side root. Its construction tests sufficiently distant spine modes against a fixed expression. It differs from $`\chi_\infty`$. Both characters are invariant under conjugation by algebra isometries. Their convex mixtures are distinct invariant states. For an integer history action $`\alpha_n`$ by repeated paired reflections, every such mixture satisfies

```math
\omega(x\alpha_n(y)z)=\omega(xyz).
```

The action can still be nontrivial. The displayed equality holds termwise for the characters by multiplicativity.

There is an exact additional selection test. Let $`a_0,a_1`$ be the first two children at the same width. For every real state the orthogonal split gives $`\omega(P_{a_0})+\omega(P_{a_1})\le\omega(P_a)`$. Impose

```math
2\omega(P_a)\le\omega(P_{a_0})+\omega(P_{a_1})\quad\text{for every }a.
```

It forces all sector values to vanish. Positivity then kills products beginning with a sector by the Gram inequality, so $`\omega=\chi_\infty`$. Conversely this character obeys the test. The added balance condition is strong enough to select a state precisely because of its conflict with positive sector mass.

> **Lean G04** · N [`g_spine_sector`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GStateSelection.lean#L153) · N [`g_spine_ne_escape`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GStateSelection.lean#L214) · N [`g_state_mix`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GStateSelection.lean#L434) · N [`g_state_mix_injective`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GStateSelection.lean#L428) · N [`g_state_selection`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GStateSelection.lean#L404) · D [`g_tick_time_nontrivial`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/clock/GHistoryTimeDraft.lean#L242) · D [`g_tick_time_correlations`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/clock/GHistoryTimeDraft.lean#L275)

## 4 Changing the unit or the domain

The scalar character annihilates commutators. Thus $`xy-yx=rI`$ in $`\mathcal A`$ forces $`r=0`$. If $`x^2=0`$, applying the character also excludes $`xx^*+x^*x=rI`$ for $`r\ne0`$. For distinct indices $`i,j`$ in a single fixed family of native defect modes take the matrix unit $`x=E_{ij}`$ and $`Q=E_{ii}+E_{jj}`$. Then

```math
x^2=0,\quad xx^*+x^*x=Q,\quad Qx=xQ=x,\quad
 Q^*=Q=Q^2,\quad \chi_\infty(Q)=0.
```

These one-mode anticommutation relations hold in a corner. Their unit $`Q`$ is different from $`I`$. They do not specify a many-mode statistics law.

> **Lean G05** · N [`g_escape_scalar_commutator`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L195) · N [`g_escape_fermion_normalization`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L202) · N [`g_mode_car`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L336) · N [`g_mode_vacuum_pair`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205EscapeCharacter.lean#L369)

### 4.1 A ladder on an infinite algebraic domain

Choose a legal lateral site with distinct incident and outgoing children. Write $`X_j`$ for its orthonormal outgoing modes, $`D=\operatorname{span}_{\rm fin}\{X_j:j\ge0\}`$ and $`S X_j=X_{j+1}`$. On this span put

```math
NX_j=jX_j,\quad UX_j=w_jX_{j+1},\quad LX_0=0,\quad LX_{j+1}=w_jX_j .
```

The finite-window construction proves independence of a support bound and injectivity of the ambient read. In particular $`L=U^*`$ on $`D`$. This is the common-domain test suggested by the finite-particle relations [der]. No unbounded operator on all of $`H_p`$ has been assumed.

**Proposition 1 · Which gains give a scalar bracket?**

For real weights and scalar $`r`$, on $`D`$ one has

```math
[L,U]=rI_D\quad\Longleftrightarrow\quad UL=rN
 \quad\Longleftrightarrow\quad w_j^2=(j+1)r\quad(j\ge0).
```

**Proof.** 
The bracket takes successive differences of $`w_j^2`$, with $`w_{-1}=0`$. The product $`UL`$ reads $`w_{j-1}^2`$ on $`X_j`$. Test on the basis, then use finite linearity.
∎

The constant unweighted shift has bracket $`|X_0\rangle\langle X_0|`$. Agreement at the first edge alone is insufficient. Additivity of lowering energy in the index together with first-edge value one gives $`r=1`$. The sum of the first $`j+1`$ orthogonal unit outputs has squared norm $`j+1`$ and realizes the required square gain if one adopts that prescription. The positive root is a sign choice. At $`r>0`$ the lowering kernel is the line of $`X_0`$, and the lowest vector is cyclic under raising.

> **Lean G06** · N [`core_window_independent`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GO6Core.lean#L24) · N [`read_injective`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GO6Core.lean#L58) · N [`arm_adjoint`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GO6Core.lean#L84) · N [`arm_ccr`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GO6Core.lean#L97) · N [`arm_vacuum_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GO6Core.lean#L172) · N [`number_factor_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GCount.lean#L275) · D [`gain_bracket_iff_squares`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/gain/GGainDraft.lean#L142) · D [`gain_calibration_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/gain/GGainDraft.lean#L222) · D [`gain_prefix_energy`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/gain/GGainDraft.lean#L277) · N [`cyclic_vacuum`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GFiniteResponse.lean#L122)

### 4.2 An exact finite implementation and a failed limit

A word of length $`m`$ in $`U,L`$ acts exactly on a span with input indices $`j<k`$ through a finite response cutoff at least $`k+m`$. Each letter enlarges the required support by at most one. Conversely every fixed response is bounded on the energy unit ball by induction on its expression. At $`r>0`$ both ladder energies on the unit modes grow without bound. No single response can agree with either ladder on the whole domain.

> **Lean G07** · N [`window_realized`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GFiniteResponse.lean#L45) · N [`word_exact`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GFiniteResponse.lean#L76) · N [`response_ball_bound`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GFiniteResponse.lean#L87) · N [`no_single_response`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GFiniteResponse.lean#L111)

**Theorem 3 · The state fails to descend**

Restriction $`x\mapsto x|_D`$ as a map into linear maps $`D\to H_p`$ does not determine $`\chi_\infty(x)`$. This obstruction is independent of the gain law. Separately, fix $`r\ge0`$. For the cutoff bracket $`K_k=[L_k,U_k]`$, the mode reads $`F(j,k)=B(X_j,K_kX_j)`$ satisfy, for $`k\ge1`$,

```math
F(j,k)=
 \begin{cases}r&j<k,\\-kr&j=k,\\0&j>k.\end{cases}
```

**Proof.** 
The outgoing sector fixes all of $`D`$ and has exterior value zero. The identity has the same restriction and exterior value one. At cutoff $`k`$ the raising coefficient on $`X_k`$ is set to zero. The last lowering square is still $`kr`$. Subtraction gives the three cases.
∎

> **Lean G08** · D [`arm_sector_fixes`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/arm/GArmStateDraft.lean#L23) · D [`escape_not_arm_extensional`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/arm/GArmStateDraft.lean#L35) · D [`finite_bracket_escape`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/arm/GArmStateDraft.lean#L60) · D [`finite_bracket_arm`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/arm/GArmStateDraft.lean#L67) · D [`mode_window_order`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/arm/GArmStateDraft.lean#L74)

| Mode index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Cutoff *k* = 5 | *r* | *r* | *r* | *r* | *r* | −5*r* | 0 | 0 |

The two iterated limits are $`r`$ when $`k`$ tends to infinity first and zero in the reverse order. For every finite cutoff the displayed diagonal sum is zero, as is the exterior value of the commutator. The cutoff changes with $`k`$. Each bracket is a finite response, whereas the infinite ladder acts on its algebraic domain. Pointwise eventual agreement on each fixed vector gives no uniform control over moving indices. This is precisely the distinction between an observed class and a future test in Paper F, §1, here with algebra elements as the inputs.

## 5 The count as a derivation

We now ask for a state and a dynamics that do fit. Let $`\mathcal O(D)`$ consist of adjoint pairs on $`D`$. Define a ground test for a real state $`f`$ by

**(5.1)**

```math
f(T^*TN)\le f(T^*NT)\qquad(T\in\mathcal O(D)).
```

All products have domain $`D`$. Equivalently, $`f(T^*[N,T])\ge0`$. This is the real algebraic form of the ground-state condition. In the complex dynamical setting with generator $`\delta(T)=i[N,T]`$ the test is $`-i f(T^*\delta(T))\ge0`$ on the differentiable domain [landsman, Proposition 4.10]. The count $`N`$ is specified by the unweighted shift and its bottom value. In particular $`[N,S]=S`$. A physical energy unit has yet to be chosen.

**Theorem 4 · One ground test suffices**

For a real state on $`\mathcal O(D)`$ the following are equivalent. The state satisfies (5.1), it passes the single test $`T=S^*`$, and $`f(T)=B(X_0,TX_0)`$ for every $`T`$.

**Proof.** 
The special test gives $`0\le f(S[N,S^*])=-f(SS^*)`$. Positivity implies $`f(SS^*)=0`$. Let $`P_0=I_D-SS^*`$. Applying the positive Gram form at the null direction eliminates $`SS^*`$ on either side of every observable. Thus $`f(T)=f(P_0TP_0)=B(X_0,TX_0)`$. Conversely $`NX_0=0`$ and $`N\ge0`$ on $`D`$, which proves the inequality.
∎

Call a global state compatible if it gives the same answer as the arm state on every pair with agreeing action on $`D`$. The bottom dyad belongs to the global algebra. Compatibility gives it expectation one, and the same sandwich argument proves uniqueness of the global vector state $`\omega_0`$ of $`X_0`$. An isometry swapping the bottom and next mode changes that read. Full inner invariance is incompatible with this ground prescription.

> **Lean G09** · N [`bottom_tail`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GArmAlgebra.lean#L221) · N [`bottom_sandwich`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GArmAlgebra.lean#L242) · N [`comm_on_shift`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGenerator.lean#L85) · N [`ground_tail`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGenerator.lean#L187) · N [`ground_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGround.lean#L82) · N [`single_probe_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGround.lean#L90) · N [`global_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GVacuumExtension.lean#L115) · N [`no_inner_extension`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GVacuumExtension.lean#L157)

### 5.1 The binary hypothesis

Let $`E_j=|X_j\rangle\langle X_j|`$ denote the actual dyads. Set $`N_k=\sum_{j<k}jE_j`$. For an arm at a binary lateral site there is a stronger statement than convergence on the span.

**Theorem 5 · Stabilization on every global observable**

For each $`a\in\mathcal A`$, $`[N_k,a]`$ is eventually constant as an element of $`\mathcal A`$. Its eventual value $`\partial a`$ is linear and satisfies

```math
\partial(ab)=(\partial a)b+a\partial b,\qquad
 \partial(a^*)=-(\partial a)^*,\qquad
 \omega_0(\partial a)=0,\quad\omega_0(a^*\partial a)\ge0 .
```

It is nonzero and agrees with $`[N,\cdot]`$ on compatible arm actions.

**Proof.** 
On the binary outgoing ray every finite expression acts by a scalar on all sufficiently late modes. Apply the result to the expression and its adjoint. The late lines are reducing, so their dyads commute with $`a`$. The change from cutoff $`k`$ to $`k+1`$ is $`k[E_k,a]=0`$ beyond the joint bound. A common cutoff proves independence of representatives and the product and adjoint formulas. The finite $`N_k`$ are positive and kill $`X_0`$, giving the two state identities. Applied to the bottom swap, the derivation sends $`X_0`$ under that derived observable to $`X_1`$.
∎

> **Lean G10** · N [`ff_ray_expr_eventual_scalar`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0172/GenesisLateralNormObstruction.lean#L111) · N [`clockCell_read`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L29) · N [`clockCell_commutes`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L55) · N [`globalClock_eventually`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L123) · N [`globalClock_leibniz`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L141) · N [`globalClock_star`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L187) · N [`globalClock_nontrivial`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L271) · N [`globalClock_ground`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L263) · N [`globalClock_stationary`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L287) · N [`globalClock_arm`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205GGlobalClock.lean#L326)

The minus sign in the adjoint rule is essential. The real commutator is not by itself the infinitesimal form of a star automorphism group. A related rigidity result is elementary. An isometry $`V`$ of the real arm fixing $`X_0`$ and satisfying $`VS=cSV`$ has $`VX_j=c^jX_j`$. Thus $`c=\pm1`$ and $`V`$ is the identity or parity. If every member of such a family is a square of another member, all are identities. This conclusion requires a real scalar multiplier and a fixed bottom vector. A two-dimensional phase action escapes that premise.

> **Lean G11** · D [`crossing_real_classification`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/parity/GParityDraft.lean#L277) · D [`crossing_divisible_trivial`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/parity/GParityDraft.lean#L308)

## 6 Which completion carries a time group?

**COMPLEX COMPARISON AND ANALYTICAL DEDUCTIONS**

Use the ordinary complex edge space $`W`$ of the separate comparison project with $`\mathfrak A=C^*(I,P_a)`$. In this representation the commutant of the whole sector family is scalar, the bicommutant is $`B(W)`$, and the norm algebra contains the compact operators $`\mathcal K`$. The quotient $`\mathfrak A/\mathcal K`$ is commutative. These are distinct conclusions about distinct algebras. For example, the bicommutant conclusion follows because every bounded operator commutes with the scalars. At the opposite end, a finite alphabet has an explicit finite list spanning the specified invariant orbit of commutator seeds. That fact concerns the chosen alphabet and orbit.

> **Lean G12** · N [`cl21_actual_finite_span`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0117/FiniteResponseWordSpan.lean#L370) · M [`omega_complex_commutant_scalar`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeComplex.lean#L157) · M [`omega_complex_sector_bicommutant`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeComplex.lean#L200) · M [`omega_complex_normClosure_commutator_compact`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/EdgeCStar/OmegaEdgeComplex.lean#L234) · M [`omega_compact_mem_normClosure`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/CompactIdeal/OmegaCompactClosure.lean#L30) · M [`omega_compactQuotient_mul_comm`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/CompactIdeal/OmegaCompactClosure.lean#L44)

Suppose the binary modes, their dyads and the reducing-line identities are represented on $`W`$. Write $`K=\overline{D_{\mathbb C}}`$ and set

```math
H_{\omega,b}X_j=\omega jX_j,\qquad H_{\omega,b}|_{K^\perp}=bI .
```

Take the diagonal domain $`\sum_j|\omega j\langle X_j,\xi\rangle|^2<\infty`$ and real $`\omega,b`$. For each sector polynomial $`a`$, choose $`k`$ as in Theorem 5. The conjugation by $`\exp(itH_{\omega,b})`$ then agrees for every $`t`$ on $`a`$ with conjugation by

```math
I+\sum_{j<k}(e^{it(\omega j-b)}-1)E_j .
```

Indeed the other phases act on reducing lines and cancel. Norm density and isometry give pointwise norm continuity on $`\mathfrak A`$. On these polynomials the generator is $`i[\sum_{j<k}(\omega j-b)E_j,\cdot]`$. At $`(1,0)`$ this is the complex multiple of the transported binary derivation.

Here *normal* means the restriction of a density-operator state on $`\mathcal B(W)`$ in this concrete representation. In the following analytical argument let $`\omega>0`$ and $`b\ge0`$. Apply $`-i\omega_{\rm st}(T^*\delta(T))\ge0`$ for $`T\in\operatorname{Dom}\delta`$ to the rank-one operator $`T=|X_0\rangle\langle y|`$, where $`y`$ is a unit eigenvector of positive energy $`e`$. This compact operator belongs to $`\mathfrak A`$ and evolves by the phase $`e^{-ite}`$. The test gives $`-e\,\omega_{\rm st}(|y\rangle\langle y|)\ge0`$. Positivity and normality give zero weight to the closed span of all such eigenvectors.

Conversely, a density supported on $`\ker H_{\omega,b}`$ passes the test by the positive frequencies of its vector correlations. For $`b>0`$ only the line of $`X_0`$ remains. For $`b=0`$ the bottom space also contains $`K^\perp`$. The finite-rank formula induces the trivial action on the quotient by the compact operators, so every quotient state also passes the ground test. Uniqueness on the algebraic arm cannot be promoted to uniqueness on $`\mathfrak A`$.

### 6.1 A ternary counterexample to norm continuity

Keep this construction but take a ternary outgoing ray, always following child zero. Write $`X_j`$ for its first-child unit contrasts and $`Y_j`$ for the binary first-child contrasts at the same roots. Write $`P`$ for the binary sector at the first root and $`Q`$ for the projection onto $`\overline{\operatorname{span}}\{X_j\}`$. In the edge representation the drop at depth $`n`$ on initial branch $`i`$ has value $`-(1-1/q)q^{-n}A_i`$, $`A=(1,-1/(q-1),\ldots)`$. This gives

```math
\langle Y_k,X_j\rangle=
 \begin{cases}
  3/4& k=j,\\
  2^{-(j-k)}/4& k<j,\\
  0&k>j .
 \end{cases}
```

At equal roots the geometric sum contributes $`(1/2)(2/3)\sum_{n\ge0}3^{-n}=1/2`$ times $`1+1/2`$. For a binary ancestor both surviving initial amplitudes are equal, giving $`1-1/2`$ instead of $`1+1/2`$ and the extra depth factor. For a binary descendant its opposite amplitudes cancel. Off-ray blocks also give zero. This mixed computation is analytical. The following links give the input formulas and the binary totality test.

> **Lean G13** · N [`r249_amp_selected`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean#L102) · N [`r249_amp_other`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_II/RESEARCH_R249_GENERAL_BLOCKS/R249_BlockPairing.lean#L107) · N [`omegaShiftedHaarMode_selected_drop`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G420IntrinsicShiftedHaarMode.lean#L90) · N [`omegaSectorLevelDrop_decay`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/GlobalOmega/FreeResponse/Rootless_Global/G264SectorShellAccounting.lean#L190) · N [`p3da_binary_modes_total`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0103/BinaryBlockReadout.lean#L60) · N [`ff_buffer_arm_gram`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0172/GenesisBilateralBuffer.lean#L114)

Consequently $`\|QY_j\|^2=9/16+1/48=7/12`$ and

```math
PX_j=\tfrac34Y_j+\tfrac14\sum_{k<j}2^{-(j-k)}Y_k,\qquad
 \|(I-Q)PX_j\|\ge\tfrac34\sqrt{5/12}-\sqrt{1/48}>0 .
```

With $`U_tX_j=e^{itj}X_j`$ and $`U_t=e^{itb}I`$ on $`K^\perp`$ the off-arm component of $`(U_tPU_t^*-P)X_j`$ is $`(e^{it(b-j)}-1)(I-Q)PX_j`$. At $`t_j=\pi/(j-b)`$ for $`j>b`$ its norm is bounded away from zero although $`t_j\to0`$. Strong continuity on vectors is consistent with the failure of norm continuity of this single projection. The constant exterior generator and this specific ray are essential.

## 7 Positive correlations under reflection

A sequence can pass the ordinary correlation test and fail the reflected one. Compare a rotating two-mode subsystem (the foil) sampled every two ticks with the amplitude retained by an internal mode after successive transfers to fresh outputs (the outlet). One bridge step is one such transfer, including the shift of the output. For the native realization, choose a bank child distinct from both the inlet and the outlet child, which are themselves distinct. This requires at least three admitted children. Under the matched calibration the two sequences are

```math
K_f(n)=\operatorname{Re}((a+i b)^n),\qquad K_o(n)=a^n,
 \qquad a^2+b^2=1,\quad b^2>0 .
```

The scalar test below applies to all real $`a,b`$ satisfying these conditions, independently of a realization. Both difference kernels $`K(|j-k|)`$ are positive. For the first take the Gram matrix of plane orbits. For the second, take orthonormal $`e_j`$, put $`v_0=e_0`$ and $`v_{j+1}=a v_j+b e_{j+1}`$. Then $`\langle v_j,v_k\rangle=a^{|j-k|}`$. Consider instead the sum kernel $`K(j+k)`$ on nonnegative integer times [jorg].

**Theorem 6 · Separating the two kernels**

The sum kernel of $`uK_f+vK_o`$ is positive on all finite real tests if and only if $`u=0`$ and $`v\ge0`$.

**Proof.** 
Let $`\zeta=a+i b`$ and write $`p(X)=\sum p_jX^j`$. The form is $`u\operatorname{Re}(p(\zeta)^2)+vp(a)^2`$. Take $`p(X)=X(X-a)(2a-X)`$. It vanishes at $`a`$ and equals $`ib`$ at $`\zeta`$. It gives $`-ub^2`$. Multiplying $`p`$ by $`X-a`$ gives $`ub^4`$. Thus $`u=0`$. Time zero forces $`v\ge0`$, which also suffices by the square formula.
∎

> **Lean G14** · D [`foil_phase`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/reflection/GReflectionDraft.lean#L89) · D [`foil_toeplitz`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/reflection/GReflectionDraft.lean#L373) · D [`outlet_toeplitz`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/reflection/GReflectionDraft.lean#L379) · D [`mixture_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/reflection/GReflectionDraft.lean#L269)

The first witness uses three positive times, the second up to four. This is a discrete scalar test on the supplied data. Euclidean continuation, distribution-valued fields and reconstruction require further work. In particular a pair of positive count frequencies from Paper F supplies neither of these kernels.

## 8 Two normalizations and an obstruction

Use the Haar convention $`q=b+1\ge2`$ of the spectral network in D1. A depth $`n`$ contains $`m_n=(q-1)q^n`$ contrast modes. The constant mode is absent. Give each mode rational weight $`\rho^n`$, $`\rho\ge0`$. Then $`Z_N=(q-1)\sum_{n<N}(q\rho)^n`$.

**Proposition 2 · A sharp thermal weight test**

A positive scalar $`c`$ with least upper bound one for $`cZ_N`$ exists exactly when $`q\rho<1`$. In that case

```math
c=\frac{1-q\rho}{q-1},\qquad 1-cZ_N=(q\rho)^N .
```

**Proof.** 
Multiply the sum by $`1-q\rho`$. Below one the remaining power becomes arbitrarily small. At or above one every level contributes at least $`q-1`$. The argument uses rational upper bounds and gives both uniqueness and the normalized remainder without postulating completeness of the rationals.
∎

For $`\rho=q^{-2}`$ the remainder is exactly $`q^{-N}`$, the single-width normalized inverse-square trace remainder of D1. Indeed $`T_{2,N}=Z_N/(q-1)^2`$ at that weight. A common normalized geometric sum identifies no thermal state or temperature. At $`\rho=0`$ only level zero contributes. At $`\rho=1/q`$ every shell has the same mass.

> **Lean G15** · N [`r181HaarMultiplicity`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G690HaarSpectralCounting.lean#L10) · N [`g_word_shell`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL188WordPartition.lean#L16) · N [`g_word_partition_threshold`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL188WordPartition.lean#L77) · N [`g_word_normalized_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL188WordPartition.lean#L172) · N [`g_word_normalized_remainder`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL188WordPartition.lean#L131) · N [`g_word_critical_exact`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL188WordPartition.lean#L291)

On a finite list of distinct pairs $`i=(v,\alpha)`$, where $`v`$ is a node and $`\alpha`$ one of its $`q-1`$ contrast coordinates, let $`D_\rho`$ have diagonal $`\rho^{\mathrm{depth}(i)}`$. The functional $`\Phi(A)=\operatorname{Tr}(D_\rho A)`$ is positive on $`A^\top A`$. For $`\rho>0`$, cyclic rearrangement gives

```math
\Phi(AB)=\Phi(BD_\rho A D_\rho^{-1}).
```

For a child prefix raising depth by one the twist multiplies the raising matrix by $`\rho`$. The weight of the identity on the ball through depth $`N`$ is $`Z_{N+1}`$. Positivity at zero weight does not license inverting $`D_\rho`$.

> **Lean G16** · D [`g_word_trace_pos`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/thermal/GWordTraceDraft.lean#L26) · D [`g_word_trace_balance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/thermal/GWordTraceDraft.lean#L46) · D [`g_word_raise_balance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/thermal/GWordTraceDraft.lean#L89) · D [`g_word_trace_identity`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/thermal/GWordTraceDraft.lean#L123)

The separate complex Gibbs calculation uses all words with one coordinate per word. For $`q>1`$, $`\rho\ge0`$ and $`q\rho<1`$ the multiplicity at depth $`n`$ is $`q^n`$, so the partition sum is $`1/(1-q\rho)`$. Its normalized vacuum mass $`1-q\rho`$ equals the *whole* depth-zero contrast mass $`(q-1)c`$. For $`q>2`$ it exceeds the mass of one contrast. When $`q=2`$ the two multiplicities coincide.

For a separate obstruction let $`\psi`$ be one normalized positive functional. Require a common $`\beta`$ with

```math
\psi(aa^*)=e^{-\beta}\psi(a^*a)\quad(a=u,s,t)
```

for a unitary $`u`$ and two isometries $`s,t`$ with $`s^*t=0`$. The unitary forces $`e^{-\beta}=1`$. Each range projection then has mass one, while their orthogonal sum is at most the identity. This contradicts positivity. The obstruction concerns these three simultaneous balance equations. For a graph with one vertex and $`q`$ loops the critical equilibrium in [graph] illustrates why divergence of a partition sum alone cannot exclude all equilibrium states. A Kubo--Martin--Schwinger condition refers to a state and a specified dynamics.

> **Lean G17** · M [`gibbs_vacuum_mass`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HaarGibbs/GibbsCyclicity.lean#L69) · M [`gibbs_word_kms_balance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HaarGibbs/GibbsCyclicity.lean#L61) · M [`no_common_height_balance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Bridge/HeightKMS/HeightKMS.lean#L35)

There is a direct finite control using the closed-return word. For two positive gaps in ratio $`1:2`$ the two-round tests on its second arm give forward weights $`a^2(1+b^4),a^2`$ and reverse weights $`0,0`$. The reverse amplitudes are read on orthogonal inlet ages. Hence no finite multiplier gives either forward weight from its reverse. Cross multiplication would erase precisely the information that invalidates the proposed balance. This is a statement about one finite protocol, with no stationarity assumption.

> **Lean G18** · D [`forward_weights`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/O6TwoGapReturnDraft.lean#L76) · D [`reverse_zero`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/O6TwoGapReturnDraft.lean#L41) · D [`test`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/O6TwoGapReturnDraft.lean#L86)

## 9 Does the angle select a causal sign?

Take the adjacent projections $`P,Q`$ in the two-plane of A with squared overlap $`\lambda=(q-1)/q^3`$. For $`h\ge0`$ define $`X_h(P)=2P-2h(I-P)`$ and similarly for $`Q`$. On this plane put $`W_h=(1+h)^2\lambda`$. Direct multiplication gives

```math
\operatorname{tr}(X_h(P)X_h(Q))=4(W_h-2h),\quad
 \det=16h^2,\quad \Delta=16W_h(W_h-4h).
```

The two ratios $`h=\lambda`$ and $`h=\lambda^2`$ arise by taking one or two rounds of the compressed overlap. In the first case $`W_h-4h=-\lambda(1-\lambda)(3+\lambda)<0`$. In the second it is $`\lambda[1-4\lambda+\lambda^2(2+\lambda^2)]>0`$. Normalizing each signed operator to trace one for $`h<1`$ preserves the sign. Let $`C`$ be the specified transport between the two adjacent charts, with base and deeper projections $`P,Q`$ and $`P',Q'`$. Require, on the whole marked plane,

```math
C X_r(P)=X_t(P') C,\qquad C X_r(Q)=X_t(Q') C .
```

The base equation holds exactly when $`r=t`$. For $`r\ge0`$ the two equations together force equal squared overlaps. A target chart with smaller overlap defeats this identification. The obstruction concerns this transport and this pair of equations.

Thus two explicit recipes on the same pair give opposite spectral types. Neither a partner-independent assignment of points, a measure on them nor an action selecting a recipe has been derived. The discrimination concerns a plane. The full operators need not have finite trace.

> **Lean G19** · D [`signed_symmetric`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L190) · D [`compression`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L203) · D [`trace_eq`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L88) · D [`det_eq`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L98) · D [`disc_eq`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L112) · D [`first_negative`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L162) · D [`second_positive`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L178) · D [`transport_obstruction`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L277) · D [`transport_base_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L227) · D [`pair_transport_gap`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/cfs/GSignedResponseDraft.lean#L243)

## 10 What would a field comparison have to preserve?

As in the survey [survey], several approaches to field theory ask different questions. The following are proposed tests for this project. None is a sufficient definition of a quantum field theory.

| Approach | Next comparison on a specified carrier |
|---|---|
| Wightman | Extend the arm domain to covariant smeared fields and test the joint translation spectrum. |
| Euclidean | Construct consistent higher correlations and test the reflected forms beyond a single sequence. |
| Haag--Kastler | Supply a spacetime indexing map and test localization and covariance there. |
| Locally covariant | Specify embeddings and their induced maps. A change of pin tests only one family. |
| Perturbative | Distinguish the static inverse of D1 from a causal propagator for a hyperbolic problem. |
| Constructive | Control moving boundary terms uniformly for the chosen observables. |
| Lattice and scaling | Compare the same observables before and after elimination of a region. |
| Functorial | Supply boundary data and verify gluing under repeated composition. |
| Factorization | Specify disjoint structure maps and determine which kernels they allow. |
| Conformal | Test correlation covariance under an actual transformation group. |
| Canonical | Fix a common unit, domain and compatible state before adjoining further modes. |
| Thermal | Identify the automorphism group and test the equilibrium condition on its domain. |

The binary derivation answers a positive coexistence question. The exterior character, the boundary bracket and the ternary projection answer three negative ones under different identifications. Paper H asks whether the binary count can have the stronger role of a spacetime translation. Paper F uses individual contacts. No equality of those clocks was needed here.

## References

- **[landsman]** N. P. Landsman. *Lecture Notes on Spontaneous Symmetry Breaking and the Higgs Mechanism*. 19 June 2012, Theorem 3.17 and Proposition 4.10. [Lecture notes](https://www.math.ru.nl/~landsman/SSB.pdf).

- **[bfv]** R. Brunetti, K. Fredenhagen and R. Verch. *The generally covariant locality principle*. Definition 2.1 and Proposition 2.3. [math-ph/0112041](https://arxiv.org/abs/math-ph/0112041).

- **[der]** J. Dereziński. *Introduction to representations of the canonical commutation and anticommutation relations*. Theorem 17. [math-ph/0511030](https://arxiv.org/abs/math-ph/0511030).

- **[jorg]** P. Jorgensen, K.-H. Neeb and G. Ólafsson. *Reflection positivity on real intervals*. Definition 2.6. [arXiv 1608.04010](https://arxiv.org/abs/1608.04010).

- **[graph]** A. an Huef, M. Laca, I. Raeburn and A. Sims. *KMS states on the $`C^*`$-algebras of finite graphs*. Theorems 3.1 and 4.3. [arXiv 1205.2194](https://arxiv.org/abs/1205.2194).

- **[survey]** M. Dedushenko. *Snowmass white paper on the quest to define QFT*. §§2--3. [arXiv 2203.08053](https://arxiv.org/abs/2203.08053).

## Sources and scope

**Place in the series.** The [Foundation paper](https://github.com/antaris82/b-ary_tree/tree/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper) supplies finite words and arithmetic. [Paper A](https://github.com/antaris82/CNNA-Research/blob/ea92ffe21dfcae811c7cb44f69da6bea43f00f00/evidence/chatgpt/cnna-paper-a-handedness-a8409e63/CNNA_Paper_A_EN.tex) develops the energy space and sectors. B treats constructive logic and analysis, C the algebraic structures, [D1](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/D1/CNNA_Paper_D1_EN.tex) the spectral calculations and D2 the time evolution. We use [Paper E, revision 3](https://github.com/antaris82/CNNA-Research/blob/5f770d236cd4eb153b18e69a99b94701edb2424e/evidence/chatgpt/papers-a-d1-e-r3-20261229/E/Manuscript.md) as the reference for the apparatus. F distinguishes a record from its admissible continuations. H tests the precompact time action. D1 and the contrast sum in §8 have the same multiplicities $`(q-1)q^n`$. The all-word comparison in G17 has $`q^n`$. The common normalized tail identifies neither the operators nor the states.

**Source revision.** [d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37).
See the [series plan](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PAPER_PLAN.md), the [interface register](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_INTERFACES.md) and [the original comparison](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/README.md), [the dynamics studies](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/dynamics/README.md) and [the literature notes](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_G/LITERATURE.md).

**Verification.** Lean 4.35.0. The native project uses its own number system without Mathlib. The separate comparison project uses Mathlib. Letters next to links identify source layers. A link can support one step of an argument. Mathematical reformulations, alternative proofs, physical interpretations and comparisons in prose have no blanket Lean certificate. The review archive maps each link to a source hash and declaration and distinguishes stored evidence from fresh checks. The four cited Mathlib modules have targeted host checks. The full comparison build is reported separately in the review record. No interacting field, vacuum selection principle or spacetime net has been constructed here.

**Editorial responsibility.** Jan Seeck, editor. Manuscript synthesis and code cross-check by ChatGPT (OpenAI). Formal contributions are attributed in the linked CNNA records. Claude and Dot reviewed the first draft. This revision is submitted for a second reading. This draft carries no release decision.
