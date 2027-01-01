# What powers a transient detector signal?

We separate three questions. Can an optical packet leave its input channel and excite another local mode? Can that excitation control energy drawn from a separate supply? Would only one of two equally prepared detectors respond? The construction below answers the first two questions in a specified model and gives a counterexample to the third. The identification of the intermediate mode with electronic matter remains open.

## A restriction on a passive apparatus

Let T be additive, let P be the same linear observation with and without a loaded reserve, and suppose P T R = 0 for the reserve alone. Then

$$P T (x+R)=P T x.$$

If T preserves energy and P is contractive, the observed energy is at most the energy of x. This argument also applies to a fixed number of steps of the same additive dynamics. It depends on exact silence, a common preparation rule and the same observation. A thresholded background need not be zero. The earlier common reflection had another difficulty. With input (3,0,0), the unilluminated arm received four times the signal energy of the illuminated arm. Its cancellation experiment required simultaneous arrival.

## A local exchange law

Use real amplitudes and the squared energy norm. On a two-dimensional plane write z = (r,v) for a stored amplitude and the incoming amplitude on the signal line. Suppose the infinitesimal exchange is linear in z at fixed material coordinate m and bilinear in m and z. A matrix G generating exchange with no instantaneous change of energy must satisfy

$$
z^T G z=0
$$

for every z. Testing (1,0), (0,1) and (1,1) forces the two diagonal entries to vanish and the off-diagonal entries to be opposite. Thus G = cJ with J(r,v) = (−v,r). The real coefficient c is free, including zero. The condition fixes neither the material dependence nor a time scale.

As a further assumption, evaluate the exchange symmetrically at the two ends of the step, absorbing the half step into c. Hold m fixed during the exchange.

$$
w-z=cmJ(w+z).
$$

The unique solution is

$$
w=\frac{1}{1+k^2}
\begin{pmatrix}1-k^2&-2k\\2k&1-k^2\end{pmatrix}z,
\qquad k=cm.
$$

The denominator is positive for every real k. The proofs of skew symmetry and uniqueness use no decision about whether m vanishes. We use c = 1 for the apparatus in these coordinates. For the optical transfer we use the same planar rotation with constant parameter one, a matched quarter turn. Perfect transfer in one step is a deliberate coupling choice. The existence of Ω modes and energy conservation alone would also permit a zero coupling.

## Two contacts in one space

Choose twelve distinct child regions at one node of Ω. Each detector uses six. Four carry two bilateral shifts. One shift brings in the optical amplitude and takes away the spent excitation. The other brings in any incident disturbance on the signal line and carries out the reading. Two further orthogonal modes hold the material coordinate and the supply. All operations act on the same completed energy space. The labels “light”, “heat”, “atom” and “cell” specify roles in this example. In particular, outgoing energy is transported with its sign intact. Thermalization has not been established.

In a single autonomous step both shifts advance, the old material coordinate controls the supply rotation, and the matched optical rotation transfers the arriving amplitude into the material mode. For each detector let l be the arriving optical amplitude, h the new outgoing spent amplitude and y the new line reading. The resulting local equations are

$$
(h,m')=(-m,l),\qquad
(r',y)=\frac{((1-m^2)r-2mv,\ 2mr+(1-m^2)v)}{1+m^2}.
$$

In particular,

$$
h^2+(m')^2=m^2+l^2,\qquad (r')^2+y^2=r^2+v^2.
$$

These equations are derived by projecting the full step, including both detectors. Each local update fixes the other detector's observed coordinates. The order used to compose the two updates therefore gives neither arm a priority in these readings. The step preserves the norm of every state in the completion. Its dependence on m generally prevents preservation of pairings between different states.

## Passage of an isolated input

Take an empty material mode, an initial store r, one optical input t at the mouth, no later optical input and an empty incoming signal line. Later outgoing waves may already be present farther down the lines. The table gives the newly written coordinates only.

| Step | Material | Supply | Signal | Spent amplitude |
| --- | ---: | ---: | ---: | ---: |
| 1 | t | r | 0 | 0 |
| 2 | 0 | r(1−t²)/(1+t²) | 2rt/(1+t²) | −t |
| Later | 0 | unchanged from step 2 | 0 | 0 |

The optical input has left the incoming rail after the first step. Its energy appears in the material coordinate, then in the outgoing spent mode. The energy of the signal is drawn entirely from the supply. With a quiet line the exact debit is

$$
r^2-(r')^2=y^2=\frac{4r^2 t^2}{(1+t^2)^2}.
$$

For nonzero t this exceeds the optical energy precisely when 2|r| > 1+t². The inequality is an algebraic consequence of the amplitude formula. The formal strict-gain theorem covers t = 1 and r² > 1. For example, r = 3 and t = 1 give optical energy 1, signal energy 9, spent energy 1 and remaining supply energy 0. No second signal is written by the same preparation. A later input sees the remaining store. Recovery of the material coordinate does not recharge it.

The transfer is largest in fractional terms at |t| = 1 and falls again at higher input amplitude. This behavior depends on the chosen symmetric exchange. It gives a direct test of the model's limitations. With no optical input a loaded supply stays quiet. An incident disturbance v on the line can appear at the output with exactly zero supply debit. A line reading alone therefore fails to identify a powered event.

## Equal energies and the interpretation of a reading

Two independent reserves permit two simultaneous discharges. Equal squared optical inputs and equal squared reserves give equal output energies even when signs differ. With two unit inputs the output amplitudes equal the respective initial reserves. This is a counterexample to inevitable exclusivity under the stated assumptions. It does not impose a detector threshold, a discrete photon number or an outcome rule. The two real incident amplitudes are prepared independently. Their relation to a single quantized source has not been derived.

A local mode on another child region is a genuine extra degree of freedom in the mathematical construction. An electronic interpretation would require an independently identified material observable, a physical energy scale and a derivation of the coupling to a charged excitation. This model supplies none of those identifications. It also has no carrier multiplication or replenishment dynamics. The proof establishes conditional energy transfer and gain, leaving the origin of the material interaction and the statistics of individual events open.
