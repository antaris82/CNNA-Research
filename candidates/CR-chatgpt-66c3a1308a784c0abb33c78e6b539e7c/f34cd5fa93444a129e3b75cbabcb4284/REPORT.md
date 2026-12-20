# A response clock, its Hamiltonian and the limits of event timing

## Statement and scope

Paper H, CR-chatgpt-66c3a1308a784c0abb33c78e6b539e7c, nonblocking extension of CL-205. Base 915dc799cc58693dece7acf4f9187d6b3c4bd914, Lean 4.35.0. This submission concerns the named energy completion, the native marked frames, a selected finite binary chart and a causal comparison. It tests a proposed identification of dynamics, distance and time by applying the same operators to the same vectors wherever possible.

**The main counterexample** is the stabilized derivative of the first arm boost. It gives a rotation that preserves positive energy and a quadratic Hamiltonian. On that same arm frame it changes a positive signed square into a negative one. Its stiffness also fails the inverse Gram test. Thus these three roles require separate compatibility proofs.

## Reuse and dependencies

The exact files and hashes in [support.tsv](support.tsv) cover the ten Paper G ingredients of CL-202, both Lie drafts of CL-205, the original CL-204 spin and CL-219 star drafts and the sealed CL-205 ArmRotation. The replay order is specified in [replay.py](replay.py). No prerequisite candidate is thereby accepted. The catalogue search covered E/F histories and phase controls, G count and signed tests, H CL-204–214 and CL-215–267. The proposed CL-268–295 work on PR 68 concerns other targets, in particular the sign perturbation proposed as CL-294. No task number in that handoff is taken here.

| Module | Key dependencies and result |
| --- | --- |
| [DynamicsCore](DynamicsCore.lean) | G685 response involution and G567 skewness imply the stiffness pairing. Quadratic variation, Hamilton equation, stationary residual and midpoint invariants follow. |
| [HistoryDynamics](HistoryDynamics.lean) | G717 and the G716 history action give finite aggregation, mixed word and midpoint histories, omitted reads and a conditional two-region obstruction. |
| [SpatialModes](SpatialModes.lean) | TransverseBasis, actual C103 charts, CL-219 compression and G212 Green columns give a mode count, a scalar stiffness and distance transport. |
| [Precision](Precision.lean) | ProfileGram and SiblingDarkGram yield the full comparable and disjoint kernel on a selected subtree, its local inverse and dual vectors. See [derivation](Precision.md). |
| [WaveBridge](WaveBridge.lean) | Phase3_0098, 0099, 0163 and 0190 tie two-step variations to response iterates and a signed transverse read. |
| [GeometryBridge](GeometryBridge.lean) | The two marked symmetry tests, G657 and native lifted units give a holonomy step criterion, a central sign and a restricted boost obstruction. |
| [ConeTime](ConeTime.lean) | G663 and finite suprema on TreeR give a covariant longitudinal join and a four-coordinate counterexample. See [the clocks](ConeTime.md). |
| [ArmCausality](ArmCausality.lean) | The same CL-205 arm rotation tests each of midpoint energy, the causal form, the inverse profile matrix and a strictly advancing timestamp. |
| [BinaryMode](BinaryMode.lean) | The two directed factors yield the weighted three-coordinate word, fixed line and cubic. |
| [Relay](Relay.lean) | Exact returns, interference, positivity and a local fourth-order coefficient. See [normalization](Relay.md). |
| [TwoReads](TwoReads.lean) | On every iterate of the fixed local word each cone satisfies a uniform two-sample inequality. |
| [TransferPolynomial](TransferPolynomial.lean) | A formal algebraic obstruction to an affine branch of the proposed scattering cubic. The spectral realization is a separate question. |

## Derivation and countercheck

**Provenance.** ChatGPT authored the proofs, including all parallel work in this session. DynamicsCore, HistoryDynamics, BinaryMode, SpatialModes, WaveBridge, GeometryBridge and TransferPolynomial reuse the earlier ChatGPT “Chat lesen” working drafts prepared on 100ee381a93dbdc3778beea4dec039075b34f099. Their original module names are preserved. The five other modules extend them in this submission. The replay pins all candidate source digests in build.log and all dependencies outside production in support.tsv. This is author evidence. The earlier G and H proofs are ChatGPT drafts, including the original StarCompressionDraft, with no reuse of later Dot candidate sources.

### From histories to an oscillator

For an expression X take half its difference from its adjoint. For any resulting skew K, or indeed any everywhere-defined K with the native skew pairing identity, set D = −K². Then

$$
\langle Dx,y\rangle=\langle Kx,Ky\rangle,\qquad \ker D=\ker K.
$$

With unit kinetic metric taken from the supplied energy pairing, define

$$
H(x,v)=\tfrac12(\|v\|^2+\|Kx\|^2),\qquad
L(x,v)=\tfrac12(\|v\|^2-\|Kx\|^2).
$$

The exact quadratic expansions yield the Hamilton vector (v,K²x) and equivalence of the weak stationary residual to acceleration K²x. On the first-order graph v=Kx one has L=0 and H=‖Kx‖². The conserved norm ‖x‖² need not equal H. This is an algebraic variation result. It does not construct a continuous flow from the genesis rule. The implicit step y−x=hK(y+x) uses h as a half-step. For any pair of solutions at common h the pairing is preserved. No general existence assumption enters the implication. The arm step at h=1 is an actual witness.

In a finite history family the skew contributions add. A common fixed vector remains a protected linear read through any mixture of admitted words and corresponding midpoint steps. Two nonzero such reads force both regional energies to remain nonzero when each region preserves its own read. Those witness hypotheses matter. The theorem does not supply two fixed reads for every pair of cones.

### What selects a frequency or a clock?

In the grouped-star commutator the visible transverse stiffness is μ(1−μ), with μ the computed gain. The balanced chart on q children has q−1 independent QStar coordinates and spans the visible rational chart. This is a local mode count. A change of q changes the count. The Green result transports the terminal distance as a squared norm under a common midpoint step whenever the initial vectors realize the Green pairings. It does not establish a continuum spatial dimension.

On the action side the calibrated scalar mode uses kℓ=1 and r=ℓ(1−ℓ). Perturbing only the middle position by d with endpoints fixed gives

$$
4(S(d)-S(0))=2(2\ell-1)d^2.
$$

The flat case and two-step refocusing of a nonzero pulse coincide at 2ℓ=1. For the actual adjacent gap 2ℓ<1. The stationary path is a strict maximum in this variation. The two-step transverse read is nonzero and reversing the reflection order reverses the signed read. This tests an actual discrete action. The k calibration is explicit.

On the marked plane the negative square of the simple action is the plane projector. A holonomy rotation (a,b) admits a finite midpoint parameter exactly when 1+a is constructively apart from zero. The parameter satisfies b=−h(1+a). The half-turn is excluded in a single finite step. On a marked four-frame a different rotation realizes a left quaternion lift. Its second step realizes the central minus sign. Commutation of the symmetric stiffness with the lifted units forces a common nonnegative squared frequency. For a generating signed pair this commutation agrees with the signed test for the stiffness. The marked example separates it from commutation of K itself. These are finite spin lifts and infinitesimal signed actions. They do not construct a full physical spin group.

The first marked boost is self-adjoint in the positive pairing. Its commutator with an energy-skew translation is self-adjoint. Requiring that bracket also to be a skew spatial translation forces it to vanish. The two reciprocal brackets then force both translations to vanish in that ansatz. This excludes a particular identification on one carrier. General covariance permits other representations.

### Applying all three tests to CL-205

For a binary arm let K represent δ(E₀₁+E₁₀), with δ the stabilized count derivation. At h=1 the four unit states run as X₀, X₁, −X₀, −X₁ and back to X₀. Thus no real function of the instantaneous unit state increases strictly at every admitted step. Retained cycle counts or an enlarged carrier evade this obstruction. The midpoint step from X₀ to X₁ preserves H on the graph. The reflected square for the first arm axis goes from +1 to −1. The rotation therefore cannot be identified with a Lorentz isometry of that form. This says nothing against using an internal oscillator as a reading device.

For every wider profile chart d>b the action of any self-adjoint projection T on a profile z cannot equal its inverse-Gram dual y. Indeed the dual pairing would give ⟨z,Tz⟩=⟨z,z⟩. Idempotence and symmetry would force ‖Tz−z‖²=0, whereas y is never a scalar multiple of z. In particular D=−K² for this arm is such a projector. This rules out the column identification in the specified transport. The inverse Gram matrix lives on coefficients. An operator equality on the energy space would require an explicit map. No claim is made for all other K.

### Competition over arbitrarily many returns

In the real triple chart define E=(3x²+y²+z²)/16 and the regional energies E±=(x²+(z±y)²)/32. The row carries the remaining 4x²/32. The word W is the fixed ordered pair of directed factors. Its skew part is 5J/32 with J³=−39J, and it fixes the line (x,x,−3x). Each nonzero point on that line gives two nonzero reads. For input (0,a−b,a+b) the designated target after one word is bounded below by 5E/32 by an exact sum of squares.

For an arbitrary triple, including the third component of the local basis, [TwoReads](TwoReads.lean) proves for each sign and every n

$$
\frac{E_\pm(W^n v)}{16}+E_\pm(W^{n+1}v)\ \ge\ \frac{E(v)}{128}.
$$

The two polynomial certificates bound 16 times the current unnormalized cone plus the squared first coordinate of 16Wv below by four times the weighted norm. Adding the missing nonnegative square gives the next cone. The identity for the norm of the iterates removes n from the right side. Hence for positive energy neither cone energy can tend to zero in this repeated-word model. In ordinary ordered arithmetic at least one of two successive readings of each cone is at least E/136. This corollary allows the two large readings to occur at different steps. Repeating W at one center differs from climbing through successive ancestors and from the simultaneous skew sum. Cone energy also differs from the predicate of a protected record.

For the specified ascent the return factor is 13/32, starting at 3/16. The exact geometric energy and the 73125/8388608 coefficient are proved at the chart level in Relay. The latter uses the prescribed overlap power and Taylor prefactor. No strong convergence or remainder estimate is imported into that statement.

### Which time enters the light cones?

The [longitudinal interval test and counterexample](ConeTime.md) separate possible first influence, influence after all contacts, coordinate-time minimization and the protected record. In one spatial dimension the two null-coordinate suprema give a covariant least common future. In the four-coordinate chart the two hits have a unique earliest common point in the first laboratory but no causally least common point. Another time coordinate ranks a different common point earlier. A detector rest frame could supply a local clock. The frame, contact set and stable write must be justified by the same model.

## Primary sources

* Project sources at the specified base and [the response calculation](https://github.com/antaris82/CNNA-Research/blob/1f82099563a6c02ef8b66bfff1ab4f05f2dff969/knowledge/reports/PAPER_H/ancestral_steering/RESPONSE_ELASTICITY.md), sections 1–4, supply the definitions and the comparison to test.
* [TomS, Einsteins Kisten, 18 December 2026 19:23, edited 19 December, page 6](https://www.physikerboard.de/topic,71596,200,-einsteins-kisten.html) asks which contact times anchor detector cones during an extended interaction. This is the question addressed in ConeTime. It supplies no proof assumptions.
* [B. Nachtergaele, H. Raz, B. Schlein and R. Sims, Lieb-Robinson Bounds for Harmonic and Anharmonic Lattice Systems (2008)](https://arxiv.org/pdf/0712.3820), Theorem 3.1, equations (3.10)–(3.12), bounds Weyl commutators for the given harmonic lattice and torus distance. The geometry and Hamiltonian differ here. A decay bound does not imply a sharply vanishing causal commutator.
* [C. J. Fewster and K. Rejzner, Algebraic Quantum Field Theory – an introduction (2019)](https://arxiv.org/pdf/1904.04051), A3 and A4, distinguish spacelike commutation from Poincaré covariance of the net. This candidate implements neither axiom as a global physical result.

## Implementation and build evidence

Run python3 replay.py CHECKOUT FRESH_OUTPUT with a clean checkout at the pinned base. [build.log](build.log) records the Lean version, source digests, targeted Lake invocation, 27 isolated compilations and 27 individual leanchecker replays. The census inspects all 2,149 constants including support and generated declarations. Only propext and Quot.sound are allowed. The twelve submitted modules contain 245 explicit public theorem declarations. [axioms.log](axioms.log) also covers ten generated results. An earlier larger polynomial certificate exhausted resources. The submitted proof uses the smaller certificates in two_source and two_target. Native caches were used. No full Lake, Mathlib or external host replay is claimed.

Run python3 controls.py for [separate rational checks](controls.log). The original control-response-elasticity.py at 1f82099 was rerun together with its control-forward-cascade.py dependency. Its 126,072 checks reproduced all fields of the stored result. These are not Lean theorem counts.

The [spectral working note](BINARY_SPECTRUM.md) and [outgoing-channel calculation](CANCELLATION_LINE.md) from the earlier ChatGPT work are included as unverified material for the first open child. The algebraic theorem no_affine_branch rules out p=u+vω solving the cubic on a set escaping every finite list, over a native field with nonzero first and last parameters. It does not identify a resolvent or prove spectral positivity. The companion scripts check.py, verify_transfer.py and scatter.py were rerun with NumPy, SymPy and SciPy. Their output in [spectral.log](spectral.log) includes finite truncations and nonrigorous quadrature. No error enclosure for the infinite dynamics is claimed.

## Result and remaining obligations

The finite and stated conditional tests are solved at candidate level. Two nonblocking extensions are registered through the task protocol. They block stronger physical interpretations, not the finite statements.

* CR-chatgpt-6dd24a86f5254392a427ef7aa10f17b7 concerns the global ordered-word sum, exact native lift including residual channels, infinite-domain stiffness comparison, fourth-order remainder and the two asymptotic cone energies. Varying the arity requires separate uniform control.
* CR-chatgpt-490a618999d646098446181686acc2b4 concerns observer-independent event construction, synchronized and accumulated detector clocks, dimension, localization and a unique stable write. Neither the carrier nor a threshold has been selected by the proofs.

## Integration and paper placement

Place the quadratic identities, holonomy, signed tests, arm counterexample and causal timing in H. Refer to the inverse kernel and mode calculation in D1/D2, to the count in G, and to the response and record distinction in E/F. Keep all drafts outside production until independent review and prerequisite integration. No independent review, production release, selection of a physical law or solution of the measurement problem is asserted.
