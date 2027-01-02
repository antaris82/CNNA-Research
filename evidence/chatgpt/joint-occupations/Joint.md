# Two possible records and the absence of a joint double record

A response at A and a response at B can each carry positive weight while the component describing simultaneous material occupation at A and B is exactly zero. The distinction depends on what the coordinates represent. We give an explicit construction on the real energy space of Ω, including the double record as an accessible state. The construction leaves the individual outcome undetermined.

## Why revisit the earlier detector model?

The earlier apparatus transported two real optical amplitudes and balanced the energy of each path separately. Under its isolated preparation, a counted local uptake cannot exceed the incident energy on that path. If both paths carry positive energy, neither can absorb the entire source energy. A common threshold strictly above half the source energy rules out two qualifying captures and leaves none for equal incident energies.

Equal incident energies do not imply equal uptake. At unit energy on each path, optical parameters 1 and 2 give uptakes 1 and 16/25. A threshold of 4/5 accepts A alone. This is a threshold-dependent classification. It does not explain exclusive absorption of the full energy. With equal full uptake, any common uptake threshold accepts both or neither.

The previous event criterion also required exactly empty material and line inputs. In the numerical example of that apparatus, adding 1/100 to the initial material amplitude at A leaves −3/500 at its optical arrival. The material credit is 88641/390625 and the following supply debit is positive. The old criterion rejects it solely because the material mode was not empty. A line disturbance of 1/100 at the funding step likewise leaves a positive net debit of 354192/591361 but fails the quiet-line test. An exclusive count based on such a rejection would be misleading.

## An explicit joint space

Use four labels per site, recording the two binary occupations of a local optical mode and a material mode.

| Label | Optical | Material |
| --- | ---: | ---: |
| empty | 0 | 0 |
| light | 1 | 0 |
| matter | 0 | 1 |
| loaded | 1 | 1 |

All sixteen ordered pairs of labels are represented by orthonormal Ω modes. The first label selects a child and the second a depth. This asymmetric indexing realizes a table of joint configurations. It does not identify two spatially separated laboratories. A material indication at a site means that its label is either matter or loaded. The double projector therefore has four basis directions. It is self-adjoint and idempotent on the whole completion.

Binary occupations, this encoding and the physical reading of the labels are assumptions. The two optical modes admit at most one occupation each. This finite system does not describe general bosonic multiple occupation. The powered detector of the earlier study has not been derived as a readout of these joint coordinates.

## Which property of the dynamics matters?

For any two participating bits rotate the pair 10 and 01 by the real matrix

$$
R(z)=\frac{1}{1+z^2}
\begin{pmatrix}1-z^2&-2z\\2z&1-z^2\end{pmatrix}.
$$

Apply the same rotation at each of the four values of the spectator bits. The 00 and 11 entries are unchanged. The splitter exchanges optical occupations. The contacts exchange the optical and material occupations within each site. A step is one splitter followed by both contacts. The same step can be iterated. These are fixed ambient rotations. They preserve all pairings and act as the identity on the orthogonal complement of the encoded subspace.

The permitted exchanges fix the connected components of the sixteen labels. Two labels belong to the same component precisely when they have the same total occupation. For example, a single excitation can occupy any of the four positions. The proof constructs a path to a representative for every label. Consequently every label function constant along the allowed exchanges factors through the total occupation. This concerns the allowed edges, even if a particular setting makes some rotation trivial.

The dynamics preserves each sector for every iteration. This is proved from the actual rotations. The choice of exchange edges is substantive. Energy conservation alone would allow other rotations. In particular, a normalized input of grade one and a normalized input of grade two both have squared norm one. The grade has not been identified with physical energy.

## One input, two inputs and a negative control

Write L and M for light and matter and 0 for an empty site. Begin with the single vector t times |L,0⟩. After splitting with parameter k and matched contacts with parameter one, the full vector is exactly

$$
t\,\frac{1-k^2}{1+k^2}|M,0\rangle+
t\,\frac{2k}{1+k^2}|0,M\rangle .
$$

There is no residual component. The squared coefficients sum to t². For k = 2 and t = 1 the amplitudes are −3/5 and 4/5. Both are nonzero. The joint double projector annihilates the state. In fact it annihilates the orbit at every unary time, including incomplete and unequal contacts.

For input t times |L,L⟩ the same matched apparatus gives double amplitude t. This control is possible because the double state was retained. The splitter fixes simultaneous optical occupation by construction. The two-input control checks accessibility, without predicting two-photon interference.

A second control rotates the empty B label into matter for each A label. It preserves energy and all pairings. Applied after complete capture at A it produces a double record from a single input. This extra contact breaks vacuum stability. There is no energy reservoir model behind this negative control.

## A weaker sufficient condition for one passage

After the splitter, occupied configurations lie on the two axes of the table. Whenever A is occupied, the only possible B label in the support is empty, and conversely. Let a local operation act identically on every column, followed by another acting identically on every row. Suppose each operation maps vectors supported on the empty label into vectors supported on the empty label. The zero vector is included. Each column with nonempty B then remains supported on empty A. Each resulting row with nonempty A remains supported on empty B. No simultaneous occupation is produced.

This argument needs neither the rotation formula nor a fixed number of excitations within the occupied site. It uses the joint support of the incident state, independent action on slices and a quiet vacuum. It does not guarantee that any record forms. The explicit matched rotation supplies that further result.

## Interference and the limits of independence

With both contacts switched off, applying the inverse splitter to the two optical amplitudes restores (t,0). At a fixed input to one step the complete B Gram matrix, including off-diagonal entries, is independent of the A contact setting. This holds for arbitrary incident vectors. The two local rotations commute on the table. No statistical conditioning or outcome sampling is assumed.

This independence does not extend to an arbitrary number of repeated splitter passages. Starting at |M,0⟩ with splitter and B parameters one and A parameter a, the amplitude at |0,M⟩ after two steps is −2a/(1+a²). The first contact can release the excitation back into light, which meets the splitter on the next step. This is an explicit path for return transport. The model contains neither a propagation speed nor a relativistic locality theorem.

## What has been resolved?

For this encoding one can have complete transfer into the two alternative material configurations with rigorously zero simultaneous material occupation. No coefficient has been discarded. A coherent vector with two nonzero components remains. A vanishing double component at each time also does not exclude distinct time-separated records. Deriving one experienced outcome, a macroscopic electrical record or a frequency law requires additional work. The central open question is why the relevant physical observables and allowed couplings should realize this joint encoding in the first place.
