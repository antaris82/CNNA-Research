# CL-286 — Native fast-axis averaging and finite neighbouring-phase readout

## Statement and scope

Claim 6687f8ccc0a042cabef95d003fb7a25a; claim base 70e879c9de0d992dfbdbb9cf92af8afcaac4ca10; published reservation/replay fbdb65ebf280021bd26f83b68b65fab8816dfe92; baseline SHA-256 1f07bac1271dc8b8d89ec06f64ef4cb362338f1987fd314c8e98ad4db4273fe9. Lean 4.35.0. Native TreeN/TreeR QStar and the actual named six-arm Ω energy carrier. The requirement concerns the uniform fast-axis squared harmonic bound, half-mass limits with possibly varying unit initial bank direction, native scaled denominator for the **oriented** neighbouring phase, and finite-window comparison using measured survival.

The two readouts below are from identical named preparations (same centre, site, unit bank vector, blank incoming and stored streams) with different post-collision rotations. The base arity coupling and window are identical. These are prescribed words on the same Ω carrier. No choice of a second Ω, no emergent automatic phase reference, no outside input adjustment, and no physical time or selected event is assumed or proved.

## Reuse and dependencies

The exact fixed-axis uniform bound already exists: `FixedLimit.norm_le_eight_over_arity_sq` is the squared harmonic moment bound (8/P)^2 at P=b+2 for every finite window, and `fixed_register_half_mass` / `moving_initial_long_half` give half-mass and long-window halves for a varying unit bank. `SixArm.any_window` / `long_halves` transfer them to actual named prepared Ω states. `AdjacentBeat.exact_rotor_ratio` and `actual_denominator` already discharge the native scaled-denominator requirement: post-collision phase equals the rotor of b+1 times the inverse rotor of b, and P²(1−r u²) tends to 16−8i. `AdjacentOmega.same_preparation` / `distinct` compare the actual words and the long-window limits, zero signed gap versus +2/5 for unit bank (1,0). The whole relevant native chain was checked before adding the new finite-window wrapper. `QuietHorizon.score_difference_tail` already gives the terminal split for the fixed rotor; no duplicate fixed-axis theorem is introduced. `NeighborSplit` separately treats nonempty incoming histories; its inlet-dependent terms are not quietly omitted in the new quiet-bank comparison. `NativeEuler` already handles real survival at a prescribed critical window, not complex phase convergence. See support.tsv (direct registered import pins, exact report sources and baseline configuration) and build-order.tsv. The full stock source ancestry is bound by the unchanged BASELINE; all 28 pins match claim base and replay. No production changes.

Proof authors ChatGPT (all 17 reused unsealed report modules, original commits in provenance.tsv and underlying analytic comparison), Dot (AdjacentWindow, exact finite residual algebra, named survival binding, tests). Existing registered kernel theorems are reusable prior work, not new authorship. Claude's previous unsealed technical checks not proof contributions.

## Derivation and countercheck

Let r be the actual native survival, u the oriented adjacent phase, q=r u² in the native complex pair algebra, H the exact finite harmonic moment, s_N=r^N the measured survival, h=1−q^N, d=P²(1−q), e=P²(1−r), d*=16−8i and Z=4/5+2i/5. The production library has the exact finite geometric identity d H=e h and d* Z=16. The new `denominator_error` proves

d* (H−Zh) = (d*−d)H + (e−16)h.

`residual_exact` identifies q^N=s_N(u²)^N, without any phase limit. `residual_norm` gives its squared norm s_N²; `residual_bounds` bounds its coordinates by one. The known finite-moment coordinate bounds and d→d*, e→16, together with the fixed inverse of d*, show `arbitrary_window`: H−Zh→0 for every window family N(b), no long-window requirement. The proof uses bounded products rather than assuming either the residual phase or the survival tends to zero. This statement quantifies over arbitrary windows, not a separately formalized joint precision modulus.

`leading_tail`, `correction_squared` and `correction_coordinate` prove the exact residual correction Z−Zh=Z q^N and its squared norm D(Z)s_N², with the corresponding signed-coordinate bound after multiplication by any squared unit initial vector. `named_register_error` and `named_window_error` bind the finite leading contrast and its vanishing error directly to the actual SixArm score difference on Ω for any varying unit bank directions. `named_survival_ledger` identifies the same s_N via the exact two-channel energy sum 1−s_N. The finite terminal statement is stronger than just an asymptotic approximation: for the unique native terminal moment t (existing MomentSpec existence/uniqueness), `terminal_tail_exact` gives t−H=t q^N, hence `terminal_gap_squared` bounds the actual finite readout's squared difference from its terminal contrast by D(t)s_N². `terminal_gap_survival` gives the bound ≤s_N² with existence of t purely natively. This is valid for N=0, all finite b and N, and all unit banks, with no division by the remaining or emitted energy. If N is long, stock gives s_N→0, recovering the terminal result; if it is short the residual cannot simply be deleted.

The fixed-axis and neighbouring words are not the same dynamical law. Adjacent phase is a real available relative **comparison** of two rotor values, not an internally selected relative clock. An arbitrary common Ω state with incoming streams is not a blank-bank preparation; use separate inlet/feedback bounds (e.g. NeighborSplit) before transferring. No intrinsic selection of u, no Born single-event selector, no full complex exponential critical-window law, and no physical time identification are claimed. These are beyond CL-286's finite readout comparison.

## Independent calculation

checks.py checks exact identities for generic rational survival factors and rational unit phases (not a claim that all native arity rotors are rational), windows including zero, three scale factors and varied unit directions. It tests dH=eh, the fixed-denominator error, residual norms, exact finite−terminal relation, squared gap/survival bound and leading readout identities. 1,184,041 exact rational predicates passed. Separate floating native rotor examples illustrate finite-window dependence only, not formal evidence. 

## Primary sources

No external literature theorem is required beyond the native geometric identity already in CL160NativeSamplingMoment. No claim about experimental detector coincidence or novelty; the project's Paper E register apparatus is a separate calibrated model. The actual primary mathematical sources here are the named Lean definitions and the proofs above, not an external probability law.

## Implementation and build evidence

Cold Lake targeted registered stock rebuilt after computer restart: 1131 jobs, exit 0, zero warnings. All 17 report modules and one new module built with warnings fatal, exit 0; all 18 kernel replays passed; 1150 constants audited (62 in AdjacentWindow), zero unexpected axioms. Audit module is a non-production probe only. No Mathlib/Classical/Nat/Int/Rat/Fin/sorry/admit/native_decide/new axioms or production metaprogram added. Standalone replay instructions and exact source pins accompany candidate. Initial development rewrite failures corrected before final isolated run; only successful fresh build and kernel results counted. See build.log, stock-build.log, kernel.log, axioms.log and source-scan.log.

## Result and remaining obligations

Candidate-ready for CL-286’s defined native scope: fresh build, kernel replay and all-constant axiom audit passed; independent review still pending. Exact uniform fixed bound and native neighbouring denominator already available; new finite comparison ties survival, actual phase, arbitrary window, and named score histories together. No new blocking child is needed for this scope. No self-review, integration or closure. Future critical-window phase limit / choice of phase-reference by actual Ω coupling is not asserted here. 

## Integration and paper placement

Integration should reuse the existing registered CL-160 endpoints and already accepted support drafts exactly once; place the comparison in Paper F with Paper E/H interfaces. No production graph changes.
