# The exact two-account criterion on the named Ω carrier

**Research status.** ChatGPT unsealed study for CL-283 and the actual-response portion of CL-288. The module imports the studies SixArmBudget and RealProtectedDecision. This is supplementary work, separate from the sealed candidate d69e0f5aee214f4da4c0463446bb014c. It grants no verification or acceptance of that candidate.

## Scope and theorem

Fix a six-arm site, arity label b and a unit post-collision rotation u. Allow an arbitrary state of the full named Ω energy completion at the chosen center p. In particular no condition of blank input, unit bank norm, finite pulse support or empty old storage is assumed. The actual two protected scores count the newly emitted packets during the first n steps. The inlet includes the old outgoing slot at index zero, then the two incoming arms. Untouched modes and old protected slots do not enter this particular balance.

For inlet a, put Iₙ = ∑_{j<n} |aⱼ|² and denote the active bank by xₙ. The Lean theorem omega_complete_decision establishes existence of I = lim Iₙ, L = lim Lₙ, S = lim Sₙ, with

    Lₙ + Sₙ + Kₙ = |x₀|² + I = L + S,
    Kₙ = |xₙ|² + (I − Iₙ) ≥ 0,     Kₙ → 0.

A finite prefix with Lₙ > Sₙ + Kₙ or Sₙ > Lₙ + Kₙ exists exactly when S < L or L < S. This is signed positive apartness in the native constructive order. The theorem omega_ledger_reads identifies each term with the named Ω word, and omega_active_drain gives active decay even with a nonzero infinite inlet.

## Why these limits exist

1. At named precision k both deep inlet arms are captured by one disjoint layer. The proof of tail_keeps_incoming uses front containment and self-adjointness, following the private two-arm calculation in GenesisLateralWindow. The index is shifted by one because the first entry precedes the lateral arms. The existing named geometric estimate ff_tail_named_two_arms and finite incoming_budget then bound every finite tail sum at j = 1 + ffTailNamedModulus(p,X,k) by 2⁻ᵏ.
2. Actual coordinate names are produced from ffNamedBlock and ffNamedPairScalar. Pair multiplication, collision, active state, pulse, input prefix and account prefix have explicitly constructed scalar representatives. The theorem limit_of_named_mod uses TreeR.tower_limit on each such lifted Cauchy family. This avoids any assumption of unrestricted sequential completeness or countable representative selection.
3. Linear splitting at a later horizon gives the estimate

       |x_{j+n}|² ≤ 2 [ rⁿ |xⱼ|² + (I_{j+n} − Iⱼ) ],

   with r the native survival fraction. The first contribution is computed by the quiet dynamics. The driven remainder is bounded by the finite energy ledger and the factor two follows from the native parallelogram identity. For precision k use j at k+3 and a rational Bernoulli delay at the same precision with any natural upper bound t on |x₀|² + I. Such a t exists by the native Archimedean theorem. The theorem named_reserve_bound proves the resulting reserve is at most 2⁻ᵏ. Its monotonicity and the two monotone accounts supply the score moduli.
4. Only after these steps does the abstract equivalence Ledger.fire_iff_terminal_apart apply. It neither imposes a positive gap nor provides a binary decision algorithm on all named inputs.

## Limits of the claim

This concerns the specified reversible word and score observable. Robustness against every formal nonnegative split of the reserve is conservative. The two-score theorem does not show that every formal continuation is physically reachable. It does not derive a detector from the ambient dynamics, select a rotation or initial phase, identify a first real instant, establish a unique protected click or assign outcome probabilities. I is a terminal quantity. Its existence alone would not give a procedure for deciding a strict real comparison. The named tail bounds explain how to control omitted inlet energy.

## Evidence

Lean 4.35.0, warnings as errors, leanchecker replay and 37 public endpoint axiom probes. All listed dependencies are contained in propext and Quot.sound. The study is unregistered and requires independent review. The build reuses compiled native dependencies and fresh study modules. No full-project build is claimed here.
