# CL-218 — Native star cancellation and conditional collective spectrum

## Statement and scope

Claim 38478761abf844c7b46ccdbe631ab090; base 982e7f4be7070b77375975ae3f2b525e7be8d451; reservation e89dcb27ccb57d1490d393c307ead8e43364ae1c; native Lean 4.35.0. Let p≤q≤m be three finite views in the same rootless Ω. Let w be the actual incoming R249 unit, D its child projection and W the span of the q admitted native child modes w_i. F_i is the actual projection at the i-th child of that child, of arity m; E is their finite sum. These are views, not times or changing ambient trees.

The adopted StarOverlap draft proves the two old/fresh overlaps, the exact squared ratio and the contrast energy fraction E(V)/E(Dw)=(p-1)/p when Dw has positive energy, independent of q-p. CrossCoupling distinguishes the old and newly admitted continuation even when the squared overlaps agree at q=2p.

New: set h=w-Dw, and write λ′=(q-1)(m-q)/(q²(m-1)). For every admitted i, the exact *adjusted* coupling ⟨h,F_i w_i⟩ is λ′ times r248Constant(p,q). It is strictly positive for m>q, including newly admitted children. Yet ⟨h,E w_j⟩=0 for every j. More generally h is orthogonal to the span of all native rescaled partner vectors t(a w_j−Ew_j), for arbitrary common real a,t. This gives one of the vanishing cross terms required for the proposed four-column representation without any square-root or division hypotheses.

## Reuse and dependencies

The three *Draft.lean files are adopted byte-for-byte from the ChatGPT Paper H research handoff at knowledge/reports/PAPER_H/local_global/. They are itemized by SHA-256 in sources.tsv. NativeStarCancellation.lean is new. Its principal dependencies are LocalStar.Rootless.r248C_project_ancestor, r249_ancestor_action, r249_amp_balanced, omegaHaarCompletion_reminimize_rebase, StarOverlap.projected_cross, CrossCoupling.old_closed and CrossCoupling.fresh. The finite-response sum uses p3bFiniteLinearSum and all admitted child labels, not an unrestricted infinite sum. The exact conditional polynomial uses CollectiveSpectrum.characteristic, factor_characteristic, loss_formula and separation. Searched the adjacent/star and Paper H handoffs and candidates; existing related full-star classification CL-219 fixes one star word and does not provide the two-pair intertwiner.

## Derivation and countercheck

Native: child_rank expresses F_i w_j as the native simplex Gram coefficient times F_i w_i. child_projected proves D F_i w_i=λ′w_i by rebase and the R249 ancestor action. The difference between the two raw couplings in CrossCoupling is exactly compensated by this projected term: ρ_q(λ+r248Constant(p,q))=ρ_p/p. The individual adjusted pairings therefore all agree; the native sum of the Gram column is zero, giving the new orthogonality theorems. For m=q the individual adjusted coupling is zero too, so no strict claim is made at that endpoint. At p=q the visible energy fraction is an unnormalized identity, not a division by E(Dw).

Analytical Hilbert comparison, not kernel-certified here: in the first pair plane (r,x) with r=Dw/√λ and x=h/√(1−λ), the two-reflection square has signed defect [[−a,s],[−s,−a]], where a=8λ(1−λ) and s=4(1−2λ)√(λ(1−λ)). Indeed P compresses to the projector onto w=√λ r+√(1−λ)x, D to the first axis; multiply and square. On the second pair plane (B,TB) associated with the normalized visible projection B of r, take TB=(μB−EB)/√(μ(1−μ)). Squaring R_D R_E gives the same block formula with μ in place of λ. The new cancellation verifies x⊥TW, and D makes r⊥TW. Within the first plane, P and D preserve its span and their commutator vanishes on its orthogonal complement by the exact crossing line and its adjoint. For the second pair the full crossing span is W with partner TW, not necessarily a single plane. The proposed observed block has Gram cross block diag(√ρ_p,0); showing that other star contrasts do not enter this block under the two actual native squares is the remaining full intertwiner step. The four coordinates would describe the block reached by w, not the entire spectrum on Ω.

The existing kollektiv.py and test_stern.py were rerun: 93 floating-point simplex controls of eigenangles and return amplitudes, including extra contrast angles on the model outside the observed block. The independent controls_exact.py performed 1536 exact rational checks on overlaps, cancellation, visible fractions and the coordinate inequalities S²>4Q and d(S−d)>Q, and 98 finite root/tail compensation checks. The strict weight inequalities for unbounded arities are not certified by those tests.

Conditionally on the four-column identification, the fast weight is (d−ξ_s)/(ξ_f−ξ_s); for adjacent p,p+1,p+2 the coordinate formulas give λ∼μ∼p⁻², ξ_f∼16p⁻², ξ_s∼4p⁻³, and d∼8p⁻². Both weights tend to one half in this adjacent family and the leading angular ratio is 2√p. This is a fixed-word scale comparison, not a time calibration.

Cone comparison in the edge Hilbert realization only: the compensated mode approaches a single inward edge in energy with squared error 2/p; neither finite exact flux balance nor the unweighted full-star sum is a continuous condition in that norm. For a fixed cone root, interior edge approximation and uniform contractivity are the strong-limit route; labels omitted by each finite arity separately obstruct norm convergence. The proposed operator-norm distance 1/2 to the unital algebra uses escaping edges at two different parents and approximation by I/2. These are analytical checks from the handoff, not checked Lean statements of cone convergence or a claim that the cone is a primitive-tree metric.

## Primary sources

P. R. Halmos, “Two Subspaces,” Transactions of the American Mathematical Society 144 (1969), 381–389, [DOI](https://doi.org/10.1090/S0002-9947-1969-0251519-5), Theorem 2, p. 385. The [original article transcription](https://paperzz.com/doc/8683378/two-subspaces) shows the standard two-projection block in generic position with positive contractions C,S and C²+S²=I. It contextualizes the two plane calculations; it does not identify a common four-column native representation, Ω labels, arity dependence, an arity clock, or a physical limit.

## Implementation and build evidence

Detached reservation checkout, Lean 4.35.0: targeted Lake dependency build (1146 jobs) followed by compilation with lean -j1 -o TEMP/MODULE.olean using the lake env LEAN_PATH plus TEMP. Each of the four sealed modules compiled and was replayed by leanchecker -v; exact command paths and build output are in build.log. The separate public declaration audit is in axioms.log. Neither a full project build nor a private/transitive environment-wide axiom scan is claimed. No forbidden proof tokens in the candidate Lean sources. Build statuses concern only this isolated package. Numeric and exact controls and their stdout are included.

## Result and remaining obligations

Partial. Native individual coupling and finite-star cancellation are checked, and the coordinate characteristic formula is checked in its algebraic model. What remains on CL-218 is the native four-column intertwiner for (R_D R_E)²(R_P R_D)² on the span generated by w, and any claimed native spectral/weight and operator topological consequences must then be stated with their hypotheses. This is the original explicit CL-218 target, not a new daughter task; no duplicate ticket is opened. Single-star resonance CL-219 is related but cannot replace it. No universal sampling or physical time follows.

## Integration and paper placement

Place the native overlap and cancellation certificate in Paper H's local/global supplement, before the conditional collective spectrum and separately from CL-219's fixed-star resonance. Leave all four source modules outside the native production import graph until independent review; adapting candidate import names is an integration step. Reuse an already integrated crossing module if available at integration time. The cone and scale interpretation must be labeled as analytical unless separately formalized.

Final replay: 88 public declarations, including 12 new declarations in NativeStarCancellation, only subsets of propext and Quot.sound. All four final modules and module replays succeeded without warnings. Initial development attempts exposed rewrite normalization and heartbeat issues; no failed development command is counted as a pass.
