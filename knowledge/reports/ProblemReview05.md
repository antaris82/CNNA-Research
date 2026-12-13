# Problem-oriented review 05 — constructive reverse mathematics

Base: 3.0206r ProblemReview04, mathematical source unchanged. Collection only. See ANCHORS.tsv for full source declarations, statement text, source and native environment hashes; no new kernel replay. New mathematical arguments below are proof proposals, not new Lean theorems. The external references were checked only at the specified locations. Dot's queue was not accessed.

## P41 — Pointwise decision, joint traces and quotient lifting

`r29UniqueBinaryChoice` (G751) is the proposition that a TreeN-indexed family of propositionally decided predicates has a joint Boolean characteristic function. Uniqueness is proved. A family of `P n ∨ ¬P n` in Prop is not a family of `Decidable (P n)` data. No claim that UBC is logically independent of LPO is established in the current base.

G760 and G774 prove the exact equivalences

- comparison choice iff positive trace choice iff Sigma1 Boolean comprehension and SequenceLifting;
- LPO and UBC iff Sigma1 Boolean comprehension and decided Sigma1 presentability.

LPO + UBC implies located choice, sequence approximation and sequence lifting (G751). UBC follows from ChoiceNN. LPO alone deciding each comparison is distinct from selecting a whole trace. Diener, Constructive Reverse Mathematics, v1.3, p.13, Prop.1.2.1, explicitly invokes unique choice in one of the implications. The project makes these distinctions formal for its own quotient representation, not a new general principle of reverse mathematics.

## P42 — Finite formula hierarchy

G764 has an actual inductive formula syntax with supplied Boolean atoms, negation, conjunction and number quantifiers via r31PairIndex. Under Sigma1 comprehension it proves characteristic functions by induction on the formula, pointwise decision and outer existential witness choice by first-true search. G755–756 and G761 provide the lower-level explicit hierarchy and choice equivalences under their premises. This is not a truth predicate for the full language of Lean; it does not quantify over arbitrary Prop atoms or over sets/functions, and no equivalence with ACA0 or a computability theorem has been established.

## P43 — Scalar versus pinned global completeness

Read `CompletenessScope`, `LiftingPrinciples`, ConsolidatedR53, R67 and R70, and G766. Named towers converge. UnrestrictedCompleteness still takes an outer Cauchy modulus; it is equivalent to CauchyApprox. ModulusFreeCompleteness is distinct. Global pinned strong completeness is exactly scalar completeness plus coherent edge-limit assembly for Cauchy sequences. Edge unique choice suffices to assemble the unique pointwise limits and hence yields an equivalence with scalar completeness. Haar class-sequence completeness has a proved lower bound by scalar completeness and upper bound by ChoiceNN; do not identify it with global pinned completeness. G766 gives the conditional equivalence of CompComplete and CompModFreeComplete for the specified Energy.PosForm under LPO+UBC.

External reference: Robert Lubarsky, On the Cauchy Completeness of the Constructive Cauchy Reals, arXiv:1510.00639, introduction and statements of Theorems 2.1 and 6.1 (HTML read). The paper distinguishes existence of a modulus, named representatives, and completeness of quotient reals and gives nonderivability in IZF_Ref. It is not a metatheoretic proof of nonderivability in Lean. Richman, Real numbers and other completions, doi:10.1002/malq.200710024, bibliographic reference only.

## P44 — Exact range and local naming

G744 proves Haar representability iff edge naming and nonempty SupData for finite sample energies. An alternative is edge naming, existence of an order LUB, and tail tightness. G746 gives rational tail tightness iff LPO, and the real equivalence under SequenceLifting. G751 gives it under UBC. G763 gives sufficient local hypotheses with LPO: named exhaustion energies, per-precision approximations, or named edges. G753 obtains the simultaneous tail-cut modulus, Haar representability, and SupData from LPO+UBC and proves bounded monotone convergence iff LPO under UBC. There is no need to reimplement these results. No converse from mere real tail tightness to universal SequenceLifting is claimed.

## P45 — Weaken the exclusion of a supplied counterprecision (CL-42)

G759's `r34BoundedEnergy_no_counterprecision` uses LPO and UBC. A stronger intuitionistic proposition follows from existing constructive order lemmas. Let f_i be the exhaustion energies, bounded above by M. Suppose the supplied negative certificate is ∃ k ∀ i ∃ n ¬(f_n ≤ f_i+ε_k). Fix k and let δ=ε_k/2>0. For the supplied n, apply `lt_cotrans` with endpoints f_i+δ < f_i+ε_k and middle f_n. The disjunction is f_i+δ < f_n or f_n < f_i+ε_k. The second contradicts the supplied negated inequality. Thus ∀ i ∃ n, f_n > f_i+δ. By finite induction in Prop, for every j≥1 there exists an index n with f_n > f_0+jδ. Archimedean property applied to (M-f_0)/δ (rational positive δ, hence available reciprocal) gives a finite j with f_0+jδ>M. Contradiction. No countable sequence of witnesses is assembled; neither MP nor LPO nor UBC is needed. This is a proof proposal based on `TreeR.lt_cotrans`, `archimedean`, add/mul order and the actual exhaustion bound. It excludes the explicit certificate, not the mere negation of tail tightness. The implication from that negation to a certificate retains its original assumptions.

Finite-window companion: for a nondecreasing f and a given horizon function F, set i_0=0, i_(j+1)=max(i_j,F(i_j)). Let d_j=f(i_(j+1))-f(i_j). Located comparison between ε/2 and ε gives d_j<ε or d_j>ε/2. For J>2(M-f_0)/ε, the second alternative cannot hold for all j<J by telescoping. Finite induction supplies j<J with d_j<ε, giving |f(s)-f(t)|<ε for s,t in [i_j,i_(j+1)]. This is metastability (finite-window stability), not a global Cauchy modulus. For rational M and f_0 the iteration bound can be computed rationally; for real M use the Archimedean witness. Diener section 1.2.2, p.15, gives the known bounded monotone metastability argument. No external novelty claim.

## P46 — LLPO and zero-product disjunction on actual records (CL-43)

Diener pp.25–26, Props.1.4.1 and 1.4.2(4), explicitly records both the pair form of LLPO and its equivalence with the real zero-product disjunction. This is known, not a new logical theorem. The project already proves cancellation and stability without omniscience, and LPO suffices for `ZeroProductDisjunction` in ApartnessStrength. Targeted search found no LLPO theorem. The following is a native proof proposal, using only existing named lemmas.

Define pair LLPO as: for p,q:TreeN→Bool, if the two hit propositions H_p=∃n,p(n)=true and H_q cannot both hold, then ¬H_p or ¬H_q. For x*y=0 choose the two regular representatives inside Prop (finite elimination, no countable choice). Their gap tests cannot both hit, by `apart_of_gap`, `apart_mul` and zero not apart from zero. LLPO makes one test all-false, hence one real zero by `eq_zero_of_no_gap`. Conversely put x=markovReal p and y=markovReal q. If x*y were apart from zero, both x and y would be apart by `apart_of_apart_mul_left/right`, hence both hit propositions by `exists_true_of_markovReal_apart`. Tightness yields x*y=0. The zero-product disjunction now gives x=0 or y=0, and `none_of_markovReal_eq_zero` supplies the respective no-hit result. All Bool tests use TreeN. No extra real completeness premise is inserted.

For the actual binary calibrated record pair at the named site and horizon, `ff_drp_source_calibrated_register_energy` gives E_L=γx², E_R=γy² with the positive gain at the binary/ternary partner. E_L E_R=γ²(xy)². Existing stability and cancellation show E_L E_R=0 iff xy=0, and E_L=0 iff x=0, similarly R. Hence the universal implication from product-zero to one record zero is equivalent to LLPO (for any fixed admissible binary site, for all input pairs). For nonnegative energies, product zero is equivalent to absence of simultaneous positive energies, using apartness of products and tightness. This is an at-most-one rule, not existence of exactly one event, positive outcome selection, or physical collapse. The same algebra applies to the two scalar sky defects x²,y²; actual sky pairing calibration is already present in 0204. The proposed endpoint is not kernel-checked.

## P47 — Bare LUB versus witnessed SupData (CL-44)

The native `UnrestrictedLUB` quantifies over arbitrary predicates and yields a bare order LUB (`IsLUB`: upper and least upper). Its proved lower bound is WLPO. `SupData` additionally includes a near-maximizing member at every precision. These are not interchangeable. Let P be any proposition and S_P(x) :≡ (x=0) ∨ (x=1 ∧ P). It is inhabited, bounded, and contained in {0,1}; no Boolean membership test is assumed.

Proof proposal: existence of a bare LUB y implies ¬P∨¬¬P. Located comparison at 1/4<1/2 yields 1/4<y or y<1/2. In the first case ¬P would make zero an upper bound and contradict leastness; in the second P would force 1≤y, a contradiction. Conversely ¬P gives LUB 0. If ¬¬P, 1 is an upper bound and every upper bound b satisfies 1≤b, because P implies 1≤b and non-strict real order is double-negation stable (`le_of_not_lt`). Thus for this family bare LUB is exactly weak excluded middle for P. No equivalence for arbitrary sets with weak excluded middle is asserted.

For Nonempty SupData S_P, choose k with ε_k<1 and use the explicitly supplied member s_k. If it is 1 with P, done. If s_k=0, u_k≤ε_k, and P would imply 1≤u_k, contradiction. Conversely P∨¬P gives constant data at 1 or 0 respectively. Thus for this same family existence of SupData is exactly P∨¬P. The universal bare LUB principle consequently implies arbitrary-P weak excluded middle, not merely WLPO. Universal witnessed SupData implies LEM. A converse for universal SupData would additionally have to address joint data selection; not claimed. This refines the earlier literature-ledger shorthand about arbitrary suprema without attributing a wrong definition to the literature.

## P48 — Exact real count strength (CL-13a)

Existing `ff_drp_unit_count_spec` and `ff_drp_count_train_balance` use QStar. The real counterpart with exact remainder is a stronger contract than the bounded-error representative count of CL-13. Define the Prop-level statement: for each x∈TreeR QStar with 0≤x≤1 there exists n:TreeN and r:TreeR QStar with x=natR n+r and 0≤r<1. Then n must be 0 or 1. Under LPO trichotomy at 1 gives n=0,r=x if x<1 or n=1,r=0 if x=1; the greater case contradicts the interval.

Conversely for any Boolean sequence p use m=markovReal p, with 0≤m≤1 from markovSeq_nonneg, eps_le_one and the named convergence (limit bounds need to be packaged). Set x=1−m. If the returned existential witness n=0, then x<1 and m>0; apartness gives a witnessed hit by `exists_true_of_markovReal_apart`. If n=1, the bounds force x=1 and m=0, hence all false by `none_of_markovReal_eq_zero`. This yields LPO. The converse is not merely WLPO because the strict remainder inequality supplies a positive margin. It is a propositional existence equivalence, not extraction of a Type-valued total function from LPO. Exact floor selection over all nonnegative reals would imply the restricted statement, and finite Archimedean search under LPO is a proposed general extension. This does not classify an arbitrary extensional approximate count with |count−x|≤1, nor give a stochastic process or physical event mechanism. Keep CL-13's error and representative-dependence obligations separate.

## Sources and scope

- H. Diener, Constructive Reverse Mathematics, v1.3 (2020), https://arxiv.org/abs/1804.05495, pp.13,15,26 screenshots inspected (Props.1.2.1,1.2.5, sec.1.2.2, Props.1.4.1–1.4.2). Survey/theorem compilation, not a claim of priority. Relevant sections only.
- R. Lubarsky, On the Cauchy Completeness of the Constructive Cauchy Reals, https://arxiv.org/abs/1510.00639, HTML introduction and statements of Thms.2.1,6.1 inspected; model proof not independently checked.
- F. Richman, Real numbers and other completions, https://doi.org/10.1002/malq.200710024, metadata/abstract only.
- A. Neumaier and T. Stoer, Measurement in a Laplacian Quantum Universe, https://doi.org/10.3390/e28111265, previously reviewed relevant sections; not reread in this round.

No numerical tests are asserted for logical implications; finite test cases cannot establish them. The source checks, anchors and hashes are machine-readable. All new propositions are deferred to the Change List. The prior 0206 native host evidence remains the only kernel evidence; comparison CL-10 and Dot integration remain open.
