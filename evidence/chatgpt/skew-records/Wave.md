# What an outgoing detector record excludes

Suppose light can return to a beam splitter while a material disturbance travels away from each contact. Can one initial optical amplitude produce two signals, each drawing energy from a different detector? In the following reversible model the answer is yes. Even a record that can never reach the opposite detector leaves this possibility open.

## A single evolution

Fix a real Ω energy space and use orthogonal modes of one common response region. Each station has an optical mode, an incoming rail, an outgoing rail, a reserve and a signal mode. The choice of modes, the order of interactions and the response law are hypotheses. The two optical modes recirculate. Propagation along the outgoing rails uses the bilateral shift on Ω, with a separate incoming half at each station. No terminal boundary absorbs energy.

Write R(t) for the rotation with cosine (1−t²)/(1+t²) and sine 2t/(1+t²). In one step the splitter R(k) mixes the optical coordinates. At each station the shift advances all old records by one place and brings the nearest incoming amplitude to the mouth. R(d) then couples the optical coordinate to that mouth. Its second output m represents material transfer. Finally R(m) acts on the local reserve and signal. The same rule acts at every step. The normalization of m in this last rotation is chosen. A microscopic law for electronic excitation remains to be derived.

The optical and transport part preserves pairings. The controlled rotations preserve total squared norm, although their dependence on the state generally precludes preservation of pairings between distinct states. Each control remains readable during its rotation. Undo both controlled rotations, then the contacts and shifts in reverse order, then the splitter. This restores every coordinate, including both reserves, for arbitrary initial data. The converse composition is also the identity.

## Two different histories

Let Pᵢ project onto the whole outgoing region of station i and D denote the powered step. A state confined to this region has no incoming, optical, reserve or signal amplitude. After its shift the mouth is empty, so the subsequent contact leaves this state in the region. All remote operations leave it there as well. Hence for i different from j and every nonnegative n,

$$
P_i D P_i = D P_i, \qquad P_j D^n P_i = 0.
$$

These are compositions of maps. In particular Pᵢ is applied to the entire state before evolution in the second identity. It removes the residual light and the supplies. Adding independent evolutions of projected pieces would require a linearity property that the powered map lacks. The old outgoing coordinates do advance unchanged even in the full experiment.

For empty incoming rails and d = 1 at both contacts, both optical coordinates vanish after the first step. No later step writes a fresh amplitude. This fixes a time window but allows two signals in that window.

## A test using the energy supplies

Count a local transfer when a previously zero signal acquires strictly positive squared amplitude and the local reserve loses precisely that amount. This operational test uses no comparison between stations. It supplies neither a macroscopic threshold nor a permanent memory.

Start with optical amplitudes (1,0), both reserves equal to one, and all other coordinates zero.

| Splitter and contacts | First step | Second step |
|---|---|---|
| k = 2, both contacts matched | A and B have signal amplitudes −15/17 and 40/41 | Neither mouth receives a new pulse |
| k = 1, d_A = 1, d_B = 2 | B receives 4/5 and produces 40/41. Residual light at B is −3/5 | A receives 3/5 and produces 15/17. The previous B record has advanced with amplitude 4/5 |

In the second experiment the splitter sends the remaining light to A. The second debit does not consume the first record. Both transfers are possible with identical initial reserve energies. For a balanced split and matched contacts, equal nonzero magnitudes also give equal positive debits by the odd sine response. This last observation is conditional on such a splitter.

## Which pair is being measured?

For two vectors x and y the skew operator gives the minor m_A(x)m_B(y) − m_B(x)m_A(y). Under matched linear transfer with empty incoming rails this equals the corresponding input determinant. Two independent unit ports attain one. Repeating the same vector gives zero by alternation for every state, even one with two positive local debits.

This sign choice matters. For k = 1/2 the antisymmetric coincidence coefficient is 1 and the symmetric sum of the same two products is −7/25. A simple skew operator represents a decomposable pair. In four coordinates the coefficients w₁₂ = w₃₄ = 1 with all others zero violate the Plücker relation for a simple pair. General bivectors require sums. The determinant calculation concerns the linear stage only. No particle statistics or many-particle measurement rule follows from the construction.

A single occupied optical coordinate here means one classical mode amplitude in the real energy space. Its identification with a single photon would require a further argument. Neither antisymmetry nor outward transport derives a unique experienced outcome. A proposed microscopic alternative must explain why two independently supplied local responses cannot both draw energy under these preparations.
