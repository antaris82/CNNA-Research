# CL-14A — problem-directed review 01

Base: 3.0206r native reconciled; original integrated 0206 kernel replay and 0206r source identity, as verified by Claude. CL-10 and release validation remain open. No Lean source change or new kernel replay. The 52 Audit 04 probes are now independently host-confirmed. The 23-row literature ledger is preserved verbatim and linked to 37 catalogue groups as a thematic overlay, not as certification of every anchor or scientific novelty.

## Method and coverage

Full lexical source pass: all 3,007 queued modules, including 508 classical comparison modules, source hashes checked. Full keyword pass over 38,312 exported metadata rows, with 11,645 hits across overlapping themes. See exact regex patterns in `scan_sources_and_metadata.py`. These are lexical hits, not individually adjudicated mathematical results. Source excerpts and exported types for 60 selected anchor rows (56 distinct declarations) are in ANCHORS.tsv. Some are previously audited anchors. No change to the 206/3007 partial semantic review baseline is claimed. A subsequent registry and documentation keyword pass hit its time limit, so its counts are not reported. Selected research documents were read separately. No novelty inference from missing keywords. Twelve selected external problem profiles in PROBLEM_MATRIX.tsv are not twelve solved open problems.

## P01 and P02: locality, duality and composition

G705 proves isotony and locality for edge-disjoint regions. G712's child-region algebra omits the parent coupling; the child cones are not a full primitive-edge cover of the parent. Therefore the example is not a direct counterexample to the spacetime-cover additivity axiom. G715 proves strict inclusion of the complement-generated algebra in the relative commutant inside the native global algebra. This is a relative Haag-duality analogue, not a von Neumann spacetime net theorem. G717 gives regional dynamics and covariance.

There is also a concrete product-independence obstruction. Choose a binary base at u and an unadmitted child c (index 2), with f=b=0. Let P be the base sector projection, Q the binary sector at omegaStep u c, x the binary unit mode with empty word, and y=p3slCreate u u f c x. The unit and fixed properties of x, sector disjointness, target fixedness of y, and its exact energy preservation follow from the listed P02 anchors and their source definitions. P and Q are orthogonal projections with PQ=QP=0. On a compatible unital operator realization their normalized vector states give omega_P(P)=omega_Q(Q)=1. A joint product extension would require omega(PQ)=1 but PQ=0. Even a common positive normalized extension with both marginals 1 is impossible, since P+Q is a projection <= I. The usual multiplication representation of a tensor product cannot be injective: P tensor Q is nonzero and maps to zero. This statement concerns the full-carrier unital region algebras and these sectors, not every possible composite or split inclusion. It does not refute Renou et al. or realize a Bell network. The recent distinction of product and operational independence motivates defining composition before translating that problem to CNNA. The displayed product extension argument is analytic, not separately kernel-formalized.

## P03: deterministic reduced dynamics

The exact fibre criterion for a read map R and step S is that R(x)=R(y) implies R(Sx)=R(Sy). With a specified section L, ff_foil_autonomy_section_iff identifies this with RS=RSLR. The retrieval in p3na_no_factor_at_root fails the criterion, whereas creation factors (p3na_create_factor). This gives a mathematically sharp distinction between autonomous reductions and reductions with hidden data. Pollock et al.'s operational quantum Markov condition involves interventions and process tensors; the above is not an equivalence with that condition.

## P04 and P05: metric and spectral obstruction

G719 gives a finite graded Dirac core. G720's separate commutator distance construction with the binary projection is unbounded on specified vector states. The latter is not a theorem about G719's operator or every Dirac choice. For the diagonal Haar rate/multiplicity law at q>=2, the G698 interval inequality gives N(x)=q^(n+1) for (q-1)q^n<=x<(q-1)q^(n+1), including zero. The ratio has limsup q/(q-1), attained on left endpoints, and liminf 1/(q-1), approached on x=(q-1)q^(n+1)-1/2. Omitting the zero mode changes neither limit. These are analytic consequences of native counts in the specified classical spectral realization, not a physical dimension or a general Weyl law. The exact test script checks 720 instances of the finite count/gap behavior.

## P06: prior KMS bridge

Already in PHASE_III/Phase3_0137/RESEARCH_REVIEW/RESEARCH_REVIEW_ZORN_CUNTZ/RESEARCH_FINDINGS.md sections 3-4: on the mean-free classical uniform q-ary boundary realization, prefix isometries C_c satisfy sum C_c C_c*=I-P_H0, and shift Haar level n to n+1. For the logarithmic generator G=log(Lambda/(q-1)), the trace Z(s)=(q-1)/(1-q^(1-s)) for s>1; Gibbs moments on C_mu C_nu* are delta_mu,nu q^(-s|mu|), tending to the canonical critical Cuntz gauge moments as s decreases to 1 (equivalently inverse temperature parameter log q for unit-degree scaling). Fixed finite levels lose all mass. This is an existing analytic comparison bridge, not newly proved or kernel-confirmed in this round; prefix action is not identified with native primitive words. External KMS and type classification must retain their own assumptions.

## P07: inverse tree response

G740/G741 give the labelled hull reconstruction and equivalence of DtN agreement and terminal distances under their precise source assumptions. Gernandt/Rohleder's finite weighted-tree inverse result is a close external counterpart. CNNA works with a prescribed primitive unweighted Omega geometry and finite terminal hulls; it does not solve general inverse conductivity or recover the entire ambient tree from an arbitrary finite sample.

## P08: A01 independent coefficient derivation

Let p>=2, f>p, N>=2. Use the orthogonal Haar blocks at forward words of length <N (Lean word order reversed), and for each cut alpha of length m=1,...,N use the angle operator compressed to this finite sum. For strict ancestors u,v of alpha, r249_ancestor_matrix_entry gives the pair entry as C times two evaluation functionals with decay factors p^{-(m-|u|-1)} and p^{-(m-|v|-1)}, where

C=(p-1)(f-p)/(p^2(f-1)).

This C is r248CEnergy after substituting native arities. r249_eval_pair and r249_eval_unit show that each evaluation has a unit Riesz vector on its balanced block. Thus the off-diagonal block operator is a rank-one dyad with squared Hilbert-Schmidt norm C^2 p^{-2(m-|u|-1)-2(m-|v|-1)}. Other off-diagonal blocks vanish: below-cut blocks are fixed, incomparable blocks are killed, distinct blocks are orthogonal, and the compressed angle is self-adjoint. This uses a compatible classical Hilbert realization of the native finite pairing. For the chosen scalar block-diagonal observable D_g, the off-diagonal commutator block multiplies by g(v)-g(u). Half the sum of squared HS norms counts each unordered block pair once.

For u a strict ancestor of v at distance d, set j=m-|v|. There are p^j cuts extending v. Their summed coefficient is C^2 p^{2-2d-3j}. Summing j=1,...,N-|v| gives

c_uv(N)=C^2 p^{1-2d}(1-p^{-3(N-|v|)})/(1-p^{-3}).

Incomparable blocks have coefficient zero. This is the missing independent derivation of A01's coefficient from the native matrix entries, not a new Lean theorem. The commutator energy is a chosen comparison functional, not an unavoidable physical energy. The exact checker independently builds the nonorthonormal balanced basis e_i-e_last, Gram G=(p-1)/p*(I+ones), inverts G and computes HS square as tr(G^-1 M G^-1 M^T). Across p=2..5, f=p+1..p+3 and N=2..3 it passes 2508 exact checks, including evaluations and pair coefficient comparisons. At p=2,f=3,N=3 the four-point resistance sums are 88064/305,79872/305,79872/305. The two largest are unequal, ruling out a tree metric for this comparison energy. Claude's independent review of the composed derivation remains requested.

## P09-P12: prior strong anchors and scope

First-hit and completeness, DRP, and complex structure selection are retained as previously reviewed high-value profiles. Existing measurement results concern calibrated energy records, not stochastic MI2 or physical collapse. The P02 product-extension obstruction supplies a separate composition question. Uniform subalphabet mass in G711 follows the ratio (q/r)^n; matching one-step normalized weights for unequal positive arities is impossible. Conditional renormalization is not excluded. No scientific novelty claim is established by this pass.

## Paper selection recommendation

Prioritize the common derivation line (energy carrier and logical costs), complex structure selection and global incompatibility, algebraic locality without independence/duality, and exact information loss of regional observations without global energy loss. Use the Weyl oscillation, inverse hull, A01 and analytic KMS bridge as supplementary consequences or distinct follow-up papers. Retain the full catalogue and all keyword hits separately. A short targeted adversarial check of the selected profiles is more valuable for manuscript decisions than counting further keyword hits. Do not equate 206 partly reviewed modules with a complete 6.85% source-code analysis.
