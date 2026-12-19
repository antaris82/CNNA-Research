# CL-204 · Which axis does the spin action select?

[HSpinClockDraft.lean](HSpinClockDraft.lean) is a native research draft. The positive-frequency calculation in §2 is an analytical comparison. Source pin `b958a992e8235a604a8268c74121b111e19ee896`.

## 1. Two actions on the marked frame

[SpinFaithfulness](../../../../PHASE_III/Phase3_0126/SpinFaithfulness.lean) separates the visible action from the left lift on the response frame. The visible action forgets the central sign. Left multiplication distinguishes the two signs on a unit vector. Conjugation of observables by a unitary and its negative always agrees. Thus measuring the conjugation action alone cannot recover that sign.

* For the visible action of all eight lifts on an actual `p3fFrame4`, the fixed vectors **in the frame** are precisely the real axis (`visible_fixed_iff`). Two diagonal sign changes force all three imaginary components to vanish. The line alone supplies neither a direction of passage nor a speed.
* Let $W$ write quaternionic coordinates into a frame and $R$ read them with the positive pairing. For a real symmetric endomorphism $T$ of the named completion, commutation on frame inputs with all left lifts is equivalent to $TW=cW$ for a real scalar $c$ (`spin_commutes_iff`). Indeed the unit lift $WR$ first confines the image to the frame. The four columns are the left multiples of $RTW(1)$. Symmetry equates each imaginary coordinate of that column with its negative. Conversely scalar action commutes there. Symmetry is essential since right multiplication by an imaginary unit commutes with the left action.
* If $TW(1)=0$, then $T$ annihilates this whole frame (`marked_spin_clock`). This rules out a nontrivial symmetric energy splitting there with those symmetries and that zero vector. It does not apply directly to an unbounded operator without a common domain or to the visible action alone.

The [signed Lie test](../lie/README.md) involves additional generators. A rotation-fixed line does not remain fixed by a nonzero boost along a spatial axis. Time translations must transform **with** spatial translations. A scalar in a commutant cannot supply that law.

## 2. A positive branch for a specified Clifford module

Read [Task15Spinor](../../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/Task15Spinor.lean#L53-L157) and [Task16PositiveFrequency](../../../../CONTINUUM_RESEARCH/MATHLIB_BRIDGE/Kinematics/Task16PositiveFrequency.lean). The type called `Spin` in this comparison represents paravectors. The real-linear Clifford action is an input to the general solution space. The concrete Weyl realization on $\mathbb C^2\oplus\mathbb C^2$ is complex linear by its matrix formula. Choose the usual Hermitian inner product, a flat time coordinate and its orientation, spatial Lebesgue measure and the Fourier convention $\partial_j\mapsto ik_j$.

In the notation of `weylAction`, $\gamma(x)(v,w)=(\sigma(x)w,\bar\sigma(x)v)$ with the bar denoting spatial sign reversal. Thus $\gamma_0$ is the Hermitian swap, spatial $\gamma_j$ are skew adjoint, and $\gamma(x)^2=((x^0)^2-|\mathbf x|^2)I$. For the sign of `diracOp`, the massless equation $(\gamma_0\partial_0-\sum_j\gamma_j\partial_j)\psi=0$ gives

$$
i\partial_t\widehat\psi=h(k)\widehat\psi,\qquad
h(k)=-\gamma_0\sum_j\gamma_j k_j
=\mathrm{diag}(\sigma(0,k),-\sigma(0,k)).
$$

In particular $h^*=h$, $h^2=|k|^2I$ and $\operatorname{tr}h=0$. For $k\ne0$, $\Pi_\pm=(I\pm h/|k|)/2$ are complementary orthogonal projections of rank two. The solution on the plus space evolves with $e^{-it|k|}$. In the chosen $L^2(\mathbb R^3,\mathbb C^4)$ representation the zero point is null. At an actual zero mode the equation would give no sign choice.

First take smooth compactly supported momentum data away from zero. The formula solves the differential equation, preserves the norm and extends by density to a strongly continuous unitary group. The Hermitian multiplier has self-adjoint domain $\{\phi:|k|\phi\in L^2\}$ since its pointwise resolvents at $\pm i$ are bounded and map into this domain. On the plus branch the energy and momentum lie on the future null cone. The opposite sign in the Heisenberg conjugation of observables follows by taking the adjoint of the Schrödinger evolution.

This constructs a conditional one-particle branch. The translation-invariant real differentiable solution space in Task16 includes functions outside these Hilbert data. A derivation from Ω would need a common complex structure, an invariant norm, maps of localized preparations, a sign convention selected by the dynamics, and compatibility with the same translations and boosts. The field algebra, CAR, quantized state, spin-statistics and local observable theory still require separate arguments. The [clock limit](../LIMITS.md) tests why a discrete count alone cannot identify this branch.
