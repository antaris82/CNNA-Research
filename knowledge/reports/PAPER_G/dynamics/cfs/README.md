# Signed Response on the adjacent R249 plane

The draft tests two possible assignments of signed operators to the **same pair** of native cuts. It also checks the existing adjacent-chart transport. All theorem names below belong to `LocalStar.Rootless.GSigned`. The source base is `8932a488320890b89753a7478fa28312c078131e`.

## What supplies the sign and the scale?

For the adjacent child c at index b, let P and Q denote the actual base and deep re-minimizations. Let p denote arity b+2 in this text. The Lean variable p is instead the anchor. Write R_A = 2A−I. On the chart, R_P acts as diag(1,−1). The actual one-step response is R_P R_Q. Its coordinates are (C,S) with C=2λ−1 and C²+S²=1. Inverting R_P recovers R_Q as the symmetric matrix with rows (C,−S), (−S,−C) by `deep_reflect`. The existing O6 linear triple is traceless for all inputs by `triple_trace_zero`. This includes the signed base reflection. The separate signed null identity in `PHASE_III/Phase3_0203/FoilResponseSky.lean`, line 50, uses a four-frame and a twisted pairing. It supplies no identification here with a trace-one operator on this plane.

We **choose** the comparison family

$$
X_r(A)=(1+r)R_A+(1-r)I=2A-2r(I-A).
$$

The native operator is pairing-symmetric on the full completion by `signed_symmetric`. Only its two-dimensional restriction enters trace, determinant and discriminant. Its two eigenvalues on the plane are 2 and −2r, read from the base chart and from the two reflection matrices. At r=1 we recover twice the unmodified reflection by `raw_signed`. Its trace vanishes. The comparison with a trace-one model is then unavailable.

`compression` reads λ=(p−1)/p³ and λ² from the unit base vector after one and two PQ rounds. Either scalar gives a parameter-free recipe once the number of rounds and the signed assignment have been chosen. Those choices require justification. The ratio also depends on the pair of cuts. No partner-independent assignment of points to all individual cuts has been established.

## The discriminant changes sign

`product_chart` gives the actual chart action of X_r(P) X_r(Q). The trace and determinant use the recovered columns. With W=(1+r)²λ, the native identities `trace_eq`, `det_eq` and `disc_eq` yield

$$
\operatorname{tr}=4(W-2r),\qquad \det=16r^2,\qquad \Delta=16W(W-4r).
$$

For r=λ the last factor is −λ(1−λ)(3+λ)<0. For r=λ² it is λ[(1−4λ)+λ²(2+λ²)]>0 since `gap_bound` gives 4λ≤1. Thus `first_negative` and `second_positive` prove opposite strict signs at every arity on the same pair. `raw_negative` also gives strict negativity at r=1.

As an **analytical comparison**, for 0<r<1 divide each point by 2(1−r) to obtain the trace-one family (I+τ R_A)/2 with τ=(1+r)/(1−r). Its product discriminant equals Δ/[2(1−r)]⁴. The sign persists. In the spin-dimension-one spectral test, the negative sign gives a conjugate pair with equal moduli. The positive sign gives distinct real eigenvalues of equal sign by the positive determinant. These comparisons do not supply a physical causal relation, a measure or a variational principle. The coefficient r here denotes only an eigenvalue ratio. No thermal, oscillator or time-generating parameter is identified with it.

## Exact transport test

`transport_base_iff` shows that the native coordinate transport intertwines the signed base points exactly when r=t. For r≥0, simultaneous intertwining of the base and deep points forces equal overlaps by `pair_transport_gap`. The deep first coordinate then determines λ because 1+r>0. For every starting chart and r≥0, `transport_obstruction` produces a chart with smaller overlap for which no target ratio t works. This tests exact intertwining along `ffFoilAdjacentTransport` across arities. It leaves genuine spatial refinement, other transport prescriptions and weaker sign-only invariance open. In particular both recipes keep their own sign across arities despite failing exact simultaneous intertwining.

## Source and replay

- `PHASE_III/Phase3_0101/AnglePersistence.lean` lines 49 and 59 give the angular mode and its unit vector. `Phase3_0200/FoilNativeFlow.lean` supplies the actual iterate and rational overlap.
- `PHASE_III/Phase3_0199/GenesisFoilAdjacentTransport.lean` line 86 gives the chart transport. `Phase3_0163/GenesisResponseGapSelection.lean` line 60 supplies arbitrarily small overlaps.
- `PHASE_III/Phase3_0201/FoilO6LieContraction.lean` lines 55 and 200 give the base reflection and the O6 triple. `Phase3_0212/CL104TwoTick.lean` supplies the rotation unit law. `Phase3_0212/C109Clock.lean` lines 473 and 486 give λ=t²(1−t) and 2t≤1 for t=1/p.

The three direct native imports are named at the top of the file. The 1,124 project source files located by following import statements matched the cache checkout byte for byte. The O6 Lie dependency was also built locally. The remaining compiled dependencies were reused. Lean 4.35.0 compiled the draft with `lean -j1 -o GSignedResponseDraft.olean GSignedResponseDraft.lean`. With the output and native dependencies on LEAN_PATH, `leanchecker -v GSignedResponseDraft` replayed it. A temporary importing probe checked all 22 named theorems and nine definitions. Axioms were within propext and Quot.sound. Exact rational recomputation of the matrix invariants for p=2 through 129 passed for λ, λ² and 1, including the trace-normalization check when r<1. The source remains an unsealed draft pending formal adoption and independent review.
