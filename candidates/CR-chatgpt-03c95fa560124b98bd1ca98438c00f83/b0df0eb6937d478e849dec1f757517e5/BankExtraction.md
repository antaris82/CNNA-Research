# CR-03c95 · A reversible preparation port and a first-read energy test

This module extends `Preparation.lean` in the same project. Its sole direct import is `Preparation`. All 38 public statements use the native names and operations of the project. The scalar field is TreeR QStar, stages use TreeN, and V is the named Ω energy completion with pairing B and energy E(x) = B(x,x). Write F for MemoryLaw.drive with fixed p, c, b, t, weak, a = cl104A b, β = cl104Beta b and r = a². The dynamical energy and survival results assume (1+r)t = 1. Both choices of weak are allowed.

## Preparation and control

Take the actual bank and spare vectors U and W of the supplied ports. They are orthonormal by cl104_gUU, spare_unit and spare_bank. Use the existing G639 operators P = r174PlaneProjection onto this plane and Q = r174PlaneComplement. Define

$$
S(x,y) = (Px+Qy,Py+Qx).
$$

The map exchanges complementary components and leaves the bank components in place. It is an involution preserving the sum of the two pairings, by orthogonality and the native projection identities. In particular S(x,0) = (Px,Qx) for **every** x. Its first output belongs to the preparation plane exactly when the second input belongs to that plane. An arbitrary auxiliary input y introduces squared error E(Qy) in the first output. See `clean`, `auxiliary_iff`, `auxiliary_error`, `involution`, `conservative`.

The one-time splitter is a chosen preparation operation. After this operation, transport Qx under F in a separate channel. Initialize the two-channel state once with Px and a second empty port. Iterate the same fixed map without resetting either port.

$$
T = S\circ(F\times F)\circ S,\qquad
(A_n,C_n)=T^n(Px,0)=(PF^nPx,QF^nPx).
$$

This is an autonomous evolution on the specified two-channel state once launched. The step is reversible and pairing preserving. Its two components are simultaneously present at every n. Together with the bypass they obey

$$
E(F^nQx)+E(C_n)+E(A_n)=E(x).
$$

See `reversible`, `step_pair`, `channels`, `run_split` and `three_budget`. No discarded energy or renormalization is used. The auxiliary carriers are copies of V. Their availability, their initialization, this coupling, the port geometry and the choice of law are additional model data.

## Prior evidence for every bank direction

Let z be the two real amplitudes at age zero in the record channel C₁. For κ = β²+(aβ)² > 0 the following hold for arbitrary source states x,y and every finite n.

$$
\begin{aligned}
B(A_n(x),A_n(y)) &= r^{2n} B(Px,Py),\\
E(C_n)+r^{2n} E(Px)&=E(Px),\\
|z|^2&=\kappa E(Px),\\
\kappa E(A_n)&=r^{2n}|z|^2.
\end{aligned}
$$

The first identity is proved on the two native rays by MemoryLaw.unrolled and disjoint. The direction update either fixes or simultaneously swaps both rays, preserving their Gram matrix. The second ray has nonzero spare component by BankPath.sine_ne. Cancellation extends the bilinear identity to both slots of the entire bank without a direction oracle or a chosen reciprocal. MovingFrame.fresh gives the first read. See `all_directions`, `record_budget`, `first_energy`, `early_budget` and `early_positive_iff`. Positive first-read energy is constructively equivalent to positive residual bank energy at each finite n. At n=0 the identity is a calibration, and for n>1 the first record precedes use. No strictly positive terminal lower bound follows, since 0<r<1.

## Which record and which source?

Every record-channel amplitude agrees exactly with the corresponding ordinary read of the prepared input Px. A fresh read at m is preserved at age i at m+i by `record_exact` and `record_shift`. If z equals the specified native ray read, then Px is exactly that ray. In this case `actual_ports` identifies Aₙ with the scaled current ray and Cₙ with the accumulated train. `next_pulse` proves that driving Aₙ alone yields the next fresh record amplitude with zero discrepancy and that this amplitude is nonzero. This is a separated usable output alongside an existing record.

For normalized x, equality to the full unit-ray read forces x itself to equal the ray by equality in the projection energy bound. Thus the apparatus cannot manufacture that ray at unit energy from an arbitrary normalized source. `delayed_edit_rejected` constructs, at every nonempty prefix length, a normalized joint alternative with identical raw prior reads and all raw intensities but a different next pulse. Its first routed read rejects the full-ray certificate. `unprepared_orbit` gives a normalized raw F-orbit outside the initial bank at every stage, using a traveling write. Bare evolution therefore does not guarantee arrival in the bank. This does not rule out other allowed source laws.

The test is a mathematical predicate. Positive energy does not select a ray, separate two terminal scores, count particles, implement a decidable equality test, or prove irreversible protection against interventions. The resource and selection questions stay open.

## Verification

Lean 4.35.0, targeted compile with warnings fatal, leanchecker replay and 38 public theorem probes. Preparation was recompiled in the joint replay. Only propext and Quot.sound occur in the probes. The supplied logs and hashes document the local author-side check. No full Lake rebuild or independent review is claimed.
