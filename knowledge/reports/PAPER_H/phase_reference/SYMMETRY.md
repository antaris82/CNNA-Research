# Relative phase and what a native test would have to preserve

The two new native drafts [PhaseSynchronizationDraft.lean](PhaseSynchronizationDraft.lean) and [ParityReadDraft.lean](ParityReadDraft.lean) use the existing scalar rotation algebra [G637](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G637HaarRotationCoordinates.lean), on the named energy completion. They express conditional identities under a common coordinate action and under an orthogonal parity involution with an anticommuting complex structure. They do not construct the positive-energy polar operator analytically used in the other notes.

## 1. Exact relative signal

For native rotation coordinates $a,b$ let $C(a,b)=\bar a b$, with conjugation implemented by `r173RotationInv`. The kernel result `corr_norm` gives $\|C(a,b)\|^2=\|a\|^2\|b\|^2$. Theorem `rotate` gives, for arbitrary rotation coordinates $q,r$,
$$
 C(qa,rb)=C(q,r)C(a,b).
$$
Hence a common unit rotation leaves the relative signal invariant (`common`). Conversely, with a nonzero squared norm of the relative signal and unit $q$, equality before and after the two rotations implies $q=r$ (`locked`). In particular if a phase reference is absent the relative signal is zero (`zero_ref`), and the other channel alone cannot create a usable signal from that reference. The theorem `recover` gives $aC(a,b)=\|a\|^2 b$. This is an algebraic recovery relative to the specified $a$, and involves no division by an undecided real.

For any endomap $J$ and anchor $e$, `read` is the pair of actual completion pairings $(g(e,x),g(Je,x))$. If a turn $T$ multiplies the two reads by $q,r$ respectively, `read_sync` translates the preceding exact equivalence to the same named carrier. Thus equality of phase rotations for two such reads can be tested by one nonzero relative correlation. The hypotheses on the reads are essential. In general the native response turns do not act complex-linearly for the positive-energy polar factor. A normalized relative-phase test in the completed representation is not yet a native operational read.

## 2. Parity and measured strengths

In [COMPETITION](COMPETITION.md) the two color classes are constructed analytically for the fixed weighted generator. The native `ParityRead` lemmas isolate a finite part of the argument: for any pairing-preserving map $G$ anticommutes with $J$ up to the native negative, a plus eigenvector of $G$ is carried by $J$ to a minus eigenvector (`transfer`). A plus and a minus vector of a pairing-preserving map have zero pairing (`color_ortho`). Two plus vectors have no cross imaginary term (`same_color_imag_zero`). Consequently their pairing strengths reduce to squares of real pairings (`same_color_read`), whereas opposite colors reduce to the squared imaginary term (`opposite_color_read`). The single-vector read on a unit plus vector equals one (`self_read`).

More generally assume $J$ preserves pairings and squares to negation. Then `half_phase_reads` and `phase_strength` give the two-coordinate rotation and conservation of the sum of their squared pairings under $x\mapsto Jx$. This agrees with the real formula for a complex line effect in [COMPETITION](COMPETITION.md). The infinite sums, the analytic parity operator and completeness of the two complex bases are not part of this kernel proof.

## 3. Reference-relative evaluation

For the completed space with $i=-J$ let $z_e=(e,x)$. If $z_e\ne0$, one may form the representative
$$
 x_e=\frac{\overline{z_e}}{|z_e|}x,\qquad
 R_{P,e}(x)=\|P x_e\|^2.
$$
This is invariant under a common scalar phase. It agrees with the original real projection read on the chart where $z_e$ is already positive real. It cannot reproduce different original reads from two representatives of the same ray. Its unnormalized form $|z_e|^2 R_{P,e}=\|P(\overline{z_e}x)\|^2$ is quartic in the real state components and does not by itself define a fixed quadratic quantum observable. The normalized form is undefined if this reference vanishes. No general native decision procedure for the required nonzero test is asserted.

A dynamic phase reference must carry at least one measurable relative degree of freedom, with nonzero signal, throughout the interval of observation. For the proposed polar factor, both the reference amplitude and the second amplitude can be small or zero. The [spectral analysis](SPECTRAL.md) tests their actual evolution. An overall sign reversal on a single complex ray, including the sign reversal after three issued decisions in [RULE](../triple/RULE.md), is inaccessible to such an invariant read. A coherent component that is not reversed under the same operations can carry a relative sign. This differs from multiplying one vector of an ordinary product state by a scalar phase, which only multiplies the product by that scalar.

## 4. Literature comparison

Loveridge, Miyadera and Busch, [Symmetry, Reference Frames, and Relational Quantities in Quantum Mechanics](https://arxiv.org/abs/1703.10434) (2017 preprint; 2018 journal article), develops observables invariant under a joint symmetry action with an explicitly modeled reference. Miyadera, Loveridge and Busch, [Approximating relational observables by absolute quantities: A quantum accuracy-size trade-off](https://arxiv.org/abs/1510.02063) (2016 journal article), analyzes conditions on a reference system that allow such approximations. These are comparison criteria. Here the amplitudes are both on the same completed $\Omega$ carrier. The tensor-product reference models in those papers do not supply a native system/reference split, the relative read, a measurement instrument, or a selecting rule here.
