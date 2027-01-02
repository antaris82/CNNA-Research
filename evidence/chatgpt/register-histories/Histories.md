# What does a record count?

A single incident optical mode can draw energy from both detectors while a joint register has exactly zero weight for the label “both”. The apparent conflict comes from two different questions. Did both supplies lose energy somewhere in the experiment? Did one transported component acquire both labels?

## A reversible register

Let H be the real Ω energy space. Use four copies indexed by two bits, with labels 0, A, B and AB. This direct sum is an explicit choice of apparatus. The existence of orthogonal modes bearing two indices in Ω does not establish a canonical decomposition into these copies.

Each copy undergoes the same linear evolution U. A splitter mixes the optical coordinates, a bilateral shift at each station moves its input into the contact and its outgoing records one site further, and a rotation couples the light to the contact. Denote the unit outgoing mouth mode at station i by eᵢ. With yᵣ = Uxᵣ, the write at that station replaces just one coefficient in each copy,

$$
y_r \longmapsto y_r + e_i\big(\langle e_i,y_{r\oplus i}\rangle-\langle e_i,y_r\rangle\big).
$$

Here r ⊕ i toggles bit i. Both stations use this rule, including the transitions to and from AB. Each write is its own inverse. To undo a step, reverse the writes and then apply the inverse transport in all four copies. No auxiliary clock or choice of a winning detector enters the rule. The bit assignment and the coupling at the mouth are prescribed.

Initialize X(0) = (x,0,0,0). The vector x is arbitrary. It may contain incident amplitudes on both ports, old outlet data or a nonempty incoming rail. The following statements hold at every finite time n.

1. X_A and X_B lie in their respective whole outgoing regional cuts. X_AB is the zero vector.
2. The sum of the four squared norms is the initial squared norm. For every test vector u, the sum of the readings against u equals the reading of Uⁿx.
3. Put mᵢ(j) = ⟨eᵢ,Uʲ⁺¹x⟩. The weight of record i is exactly

$$
\|X_i(n)\|^2=\sum_{j=0}^{n-1}m_i(j)^2 .
$$

Indeed the shift keeps the entire marked region inside itself and leaves a vacant mouth. The earlier marked components therefore have zero amplitude at either writing point. The new coefficient comes from the unmarked copy, orthogonal to the earlier record, and cannot produce AB. Exchanging coefficients preserves their sum and the sum of their squares. The inverse of U transfers each test vector back one step and gives the reconstruction identity by induction.

Without transport a second toggle at the same place can erase a mark. A finite cyclic rail illustrates the failure once a record returns. A separate limitation follows from the quantifier over x. Even two incoming pulses placed inside the same initial vector cannot give AB. Thus the vanishing theorem alone cannot certify that there was one physical excitation.

## The number operator and the supplies

On the outlet basis at position j the native ladder number operator has eigenvalue j. The actual optical and contact step sends that vector exactly to position j+1. The eigenvalue increases by one even when the norm and the number of already written components stay fixed. On this rail the operator measures position. Its eigenvalue cannot serve as a conserved excitation count.

In parallel consider the original powered evolution D, with the same initial x. For each station the tagged coefficient mᵢ(j) is exactly the control seen by the powered apparatus at step j. This holds for arbitrary initial reserves, signal levels and incoming rails. The reason is that the controlled amplifier only changes the reserve and signal coordinates. With R the rotation used at the amplifier,

$$
(c_i(j+1),s_i(j+1))=R(m_i(j))(c_i(j),s_i(j)).
$$

Thus cᵢ² + sᵢ² is constant for each detector. A positive net transfer is the increase in sᵢ². The stricter event test used here also requires an initially zero signal. The supply identity applies even when this test fails. These are local supplies in the original nonlinear evolution. No separate batteries are assigned to superposed register values.

Take unit light on port A, unit reserves and otherwise empty modes. With splitter parameter 1 and contact parameters 1 and 2, B draws energy first and A draws energy next. The accumulated weights after two steps are 16/25 for B and 9/25 for A. The AB component remains zero. The two debits and the all-time zero are formal results. The fractions are separately checked by exact arithmetic.

## Two independently prepared inputs

For two distinguishable preparations x and y retain separate arguments. The ordered product of readings is K(f,g) = f(X)g(Y). Both arguments evolve by the same reversible register step, implemented by composing each probe with that step. This works for arbitrary two-argument kernels, with the factorization result restricted to product preparations.

For unit inputs on opposite ports, zero splitter parameter and matched contacts, the ordered A,B reading is exactly one after a step. Combining the same two optical amplitudes in one unmarked vector gives two unit local readings and zero AB. The independent product therefore answers a different question. It is an added model for distinguishable inputs, without a derivation of exchange statistics, a common saturating detector for two particles or a general many-body Hilbert space.

The two alternatives can coexist with positive weights. Neither a unique outcome nor a frequency law follows. A microscopic account still needs to explain why an electronic transition should implement this particular write and which physical preparation warrants a single argument.
