## Statement and scope

CL-213, active ChatGPT reservation eb097314bc7a4228b75862164d379c18,
canonical replay fb211fae481b8c944a77e21828d4eb940dc76515, claim source
d0140863165403239374c851431a5cad20917fe7. Partial native proof of varying
rotor phase limits and actual carried adjacent two-tick phase and mesh
bounds, including an explicit alternating-list test. The actual regional
response iterations and chart transports from the prior sealed SuccessorClock
are reused; chart transports and the chosen stage lists are inputs, not
derived primitive refinements. Scope is native TreeR QStar and TreeN.
No physical time, Ω autonomous controller, ambient weak semigroup or
full complex/logarithm assertion.

## Reuse and dependencies

The sealed prior CL-213 SuccessorClock and independently accepted CL-242
attempt 5366b8d31b3e4cb7abe249f0f7f63244 (proof authors ChatGPT and Dot) supply
the native metric, Cayley phase estimate, dyadic reference limit, finite
transported run and read. All 22 reused unintegrated sources are copied
byte-identically and source hashes pinned in support.tsv. This candidate
therefore declares ChatGPT and Dot as proof authors. Productive CL104TwoTick,
FoilNativeFlow, C109Clock and CL160NativeSamplingMoment supply the actual
rotation and inverse-arity/gap formulas and inverse-arity convergence.
The production cache was built at 7627d73d; no productive Lean files changed
between that commit, the claim source, c2853b41 and fb211fae.
Dot's distinct successor-transport CR was checked as nonblocking and not
silently imported as a primitive transport theorem.

## Derivation and countercheck

1. VaryingRotorBudget: for finite oriented unit rotor lists with chord lengths
d_i <= δ, product error to the Cayley phases is <= 2 sum d_i² <= 2δ sum d_i;
native convergence of the distance for vanishing mesh and bounded chord sum.
2. VaryingRotorReference: distance of product to reference(S,j) <=
3δS + 2 S² eps(j). Parameter comparison <= |a-b| + (a²+b²) eps(j),
a,b nonnegative. With δ→0 and S→x, real parts converge to the native
PhaseLimit x (existing phase_exists proves existence).
3. ActualAdjacentMesh: q_b² is the exact CL104 adjacent two-tick unit rotor.
Its imaginary coordinate is nonpositive from lambda and native inverse-arity
inequalities. Conjugate only to apply the positive-orientation metric proof;
the full conjugate product has identical real read. No physical inverse
response is introduced. Put r_b=inv(r249P b), lambda_b=r_b²(1-r_b).
The exact native chord d_b=4 r_b sqrt((1-r_b)(1-lambda_b)) satisfies
d_b <= 4 r_b <= d_b+8 r_b². Uniform mesh 4 r_i for every stage b>=i
converges to zero. For finite stage lists with all b>=i the sums H_i=Σ r_b,
S_i=Σ d_b obey S_i <= 4 H_i <= S_i+8r_i H_i. Thus H_i→h implies S_i→4h.
The actual chart-transported read of the unit input converges to PhaseLimit(4h).
4. AdjacentAlternatingTest: prescribed alternation i, succ i, exactly
r248Arity i=i+2 pairs (native TreeN); H_i=2-inv(r249P(succ i))→2,
hence actual chart-transported scalar read limit PhaseLimit(8). The family
is a constructed test, not a derivation of physical clock scale.
The bounds hold for arbitrary finite stage lists with carried orientation,
including the empty list. Real-part equality does not imply equality of
unconjugated complex rotations or ambient operators.

## Primary sources

CNNA native source declarations in the exact repository and pinned support
candidate files above; Paper H order supplement CLOCK.md and TRANSPORT.md
at claim source d0140863. No external theorem is needed for these native
algebraic metric and convergence deductions. The analytic logarithmic
harmonic-window identification is intentionally not claimed as proved.

## Implementation and build evidence

Four new Lean files, 8+21+31+7=67 theorem declarations. Lean 4.35.0,
isolated elaboration with warningAsError, each final module replayed
with leanchecker exit 0, all 67 external axiom probes only propext and/or
Quot.sound. Original SuccessorClock reused and re-elaborated separately.
No Mathlib, no sorry, admit, native_decide or classical in four new files.
No new full project build; exact previously built native cache reused.
Raw final kernel and axiom outputs and build.log bind the actual checks.
Initial kernel PATH problem and missing optional CR66 import were corrected;
final source uses available exact native closure. No independent review
of these four new modules was performed.

## Result and remaining obligations

PARTIAL, not candidate_ready. The mesh shrinkage and scalar phase transfer
are now derived for actual adjacent rotations in the explicitly chart-transported
finite read. Uniform ambient-tail bound on Ω and autonomous primitive
chart/edge overlap/transport remain open. Derive H_i→log rho (or native
construction) for actual consecutive arity windows with endpoint ratio rho.
The concrete alternating scalar limit is not an ambient weak semigroup,
and the stage schedule itself is not derived from primitive refinement.
No task closure, positive terminal energy, Lorentz time or paper release.

## Integration and paper placement

Paper H, order supplement, CL-213. If independently reviewed later,
integrate at the narrow native FoilNativeFlow / finite transported phase
layer, keeping explicitly selected transport and carried orientation
visible. CL-242 dependency integration and independent candidate/receipt
checks remain separate. No config, production or catalogue path is edited.
