# Quiet native six-arm energies and robust majority

These are unsealed ChatGPT studies for CL-283, CL-284 and CL-288. The proofs use the six-arm preparation, the native adjacent foil orientation, the two packet scores, and the certified remaining-energy criterion. They do not select a phase, impose a positive gap, sample a distribution or derive a single recorded event. The detector observable and the six-arm dynamics are specified inputs. The result concerns this construction on the actual named Ω energy carrier.

## Exact image

At fixed frame and arity let z = (a, β) be the rotor, r = a² ∈ (0,1), and v the unique solution of (1 − r z²)v = 1 − r. All formulas use native rotation coordinates and TreeR QStar. The actual history starts at SixArm.prepare p c x for a unit active coordinate x with empty incoming stream and empty stored tape. SixArm.snapshot and the integrated fixed_register_limit give terminal scores L = (1 + g)/2, R = (1 − g)/2 for g = Im(x²v).

Set K = 1 + 3r. MomentGap.rotor_moment gives K|v|² = 1 − r. QuietTerminal.scaled_moment sharpens this to K conjugate(v) = 1 − r z². Both L and R are strictly positive. For x = (1,0) the gap is strictly negative. For x = (0,1) it is strictly positive. This uses the native orientation β < 0 and a > 0.

QuietTerminal.actual_gap_image proves the equivalence between a unit preparation attaining the two specified score limits for a scalar y and K y² ≤ 1 − r. The necessity follows from the norm of x²v. For sufficiency, normalize the denominator and take its constructive half-angle in the right half-plane. This yields a unit q with q²v = m > 0. For y² ≤ m², take a second half-angle from the unit vector (√(m² − y²),y)/m. Compose both unit rotations. The construction covers zero and both extrema. In particular actual_quiet_tie gives exactly L = R = 1/2 for each fixed arity with no incoming energy. No generic assertion that all autonomous Ω dynamics have such a tie is made.

## Logical consequence on actual preparations

QuietDecisionLogic.accounts uses the two actual prefix scores and the exact reserve rⁿ. Fires means that at some finite n one score strictly exceeds the other plus the entire remaining reserve. Tied means that both score sequences converge to the same real. Fires is equivalent to positive apartness of the terminal signed gap from zero. Absence of firing is equivalent to a tie, and actual_no_lock constructs such a quiet unit preparation for every p, c, b.

For any native real a, gap_probe normalizes (1,a) to (k,ka) with k > 0. The attained gap mka is apart from zero exactly when a is apart from zero. Thus universal classification of all quiet unit preparations as tied or eventually firing, at one fixed frame and arity, is equivalent to TreeR.LPO. Universal conversion from a negated tie to a positive finite witness is equivalent to TreeR.MarkovPrinciple. The logical principles occur as propositions in equivalences. The proofs assume neither as an axiom. An actual strict witness requires neither universal principle. None of these statements derives an earliest physical measurement, an exclusive occupation or Born weights.

## Replay

The sources import the canonical unsealed studies JointStep, SixArm, TwoPulse, SixArmBridge, OmegaTransfer and MomentGap, registered Phase3_0212.C109Main, plus the accompanying RealProtectedDecision draft. FixedLimit was also replayed. Dependency hashes and replay messages are in dependencies.log and extra.log. With the registered native dependencies and these draft oleans on LEAN_PATH, compile QuietTerminal then QuietDecisionLogic with Lean 4.35.0 using -j2 -DwarningAsError=true -o NAME.olean NAME.lean, then run leanchecker -v NAME and the supplied audit queries. Author-side checks of these two modules cover 27 and 9 public endpoints respectively. A trusted independent review and any subsequent production integration remain separate.

## No common finite deadline even at fixed arity

QuietHorizon.score_difference_tail identifies the finite difference exactly as g(x) − rⁿ g(x zⁿ). The second factor has absolute value at most m, where m² = (1−r)/(1+3r) and 0 < m < 1. Given any proposed horizon n, choose the attained positive gap y = m rⁿ(1−m). Its finite difference at n lies between −rⁿ and rⁿ, so neither strict lock holds at that time. Persistence excludes every earlier lock as well. Positive apartness still forces eventual firing. This proves QuietHorizon.unbounded_firing_time for the actual score histories at every fixed p, c, b. It excludes a uniform deadline over preparations that eventually fire. It allows input-dependent bounds from a supplied positive gap.

The additional draft imports QuietDecisionLogic and FixedLimit. Build and replay it last with the same commands and the accompanying horizon audit, covering five further public theorems. All three drafts jointly have 41 public theorems.

## Local sign instability at a tie

QuietStability.perturb_both_sides constructs one tied quiet unit q and, for every dyadic precision k, two quiet unit perturbations x and y. Both squared distances to q on the actual named Ω energy carrier are at most 2⁻ᵏ. One gap is positive, the other negative, and both eventually fire. Explicitly take t = 2⁻⁽ᵏ⁺¹⁾ and a = √(1 − t²). The rotations q(a,±t) have signed gaps ±2mat, and the squared distance to q is 2(1−a) ≤ 2t². These results concern the stability boundary of this particular two-score readout. A tie is neither a stable winning side nor an isolated point of the preparation space. The four additional public endpoints follow QuietHorizon and use the exact native frame pairing.

## Arity refinement

TerminalScale proves the upper bound |g| ≤ 4/P for P = b+2, and convergence to zero uniformly over arity-dependent choices of initial unit phases. Its squared maximal gap result is P²D(v) → 4, using 4 P²D(v) = P²(1−r) (1+3D(v)). QuietTerminal.max_gap_attained identifies D(v) as the exact squared maximum. A strict finite lock requires reserve k < 8/P. These 15 endpoints were reconstructed from the common draft and rerun. They concern quiet fixed-rotor histories only. The total for the five studies is 60 public endpoints.
