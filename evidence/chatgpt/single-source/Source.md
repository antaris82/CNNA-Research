# Does one occupied source mode force one powered response?

A single incident mode and two local supplies evolve in one real energy space on Ω. We count a response only when an optical transfer into an initially empty material mode is followed by a positive supply debit into a quiet signal line. In this model, with both detectors operational, **there is exactly one such response if and only if one optical path is dark at the splitter**. Unequal contacts and unequal travel times do not remove the double response when both paths carry energy.

## One initial state

Write A and B for the two sets of six child regions. Index zero on an incoming rail is the mouth of its local contact. The splitter acts before each transport step at index 1 of the A rail and index 2 of the B rail. Its first input is the source port. Its second input is empty in the preparation under study. The optical part of the initial state is exactly one normalized basis mode multiplied by t. Supply amplitudes u and v occupy two orthogonal storage modes. The full initial energy is

$$
u^2+v^2+t^2.
$$

There are no independently supplied downstream arm amplitudes. The source port is embedded in the incoming rail. The preparation does not derive light production by an emitter. In particular, a unit vector in this real space is not by itself a quantized one-photon state.

Every step applies the same splitter rotation followed by the same two local updates. No rule inspects which detector is brighter, arrived earlier or has already emitted a signal. All operations act on the full completed space. For a real parameter z let

$$
C(z)=\frac{1-z^2}{1+z^2},\qquad S(z)=\frac{2z}{1+z^2},
\qquad R(z)=\begin{pmatrix} C(z)&-S(z)\\ S(z)&C(z)\end{pmatrix}.
$$

With splitter parameter k the two outgoing amplitudes are C(k)t and S(k)t. Their squared sum is exactly t². They reach the two mouths after one and two updates, respectively. These are prescribed transport distances in units of the discrete shift. No identification with a laboratory duration or a relativistic effect is implied.

## Local balance and counting

Let l denote incident light, m the material amplitude, r the stored amplitude and b an incoming disturbance on the signal line. Each detector has its own optical parameter h and drive coefficient g. Write q for the new outgoing optical amplitude and y for the new signal. The projected equations of the full map are

$$
(q,m')=R(h)(l,m),\qquad (r',y)=R(gm)(r,b).
$$

The second rotation uses the old material state. In particular the supply is drawn on the update after capture. Both terms have independent accounts,

$$
l^2-q^2=(m')^2-m^2,\qquad r^2-(r')^2=y^2-b^2.
$$

The observed outgoing optical mode can contain unabsorbed light as well as a returned material contribution. It has no thermal interpretation here. An incident signal-line disturbance can give a reading with no debit at all.

A detection at site j and time n requires an empty material mode immediately before capture, positive material energy gained from light, and a positive signal energy paid in full from the local supply on the following update with an empty incoming line at that update. Both strict debits and the two balance equations are required. The definition has no threshold or exclusion between sites. The time index denotes the state before optical capture. With incomplete capture, the material mode may retain energy for many steps and write additional signal samples. The count concerns distinct capture events. It does not count every later sample as a new event.

## Classification

Assume t, u, v and both h and g for each detector are constructively apart from zero. The coupling coefficients are chosen independently of the outputs. The two travel distances are fixed as above. At its only possible arrival each detector is still ready. For incident amplitude l its material amplitude becomes S(h)l. The next line amplitude is

$$
y=S(g S(h)l)r.
$$

For l apart from zero both transfers are strictly positive in energy. Other times are excluded because the only incoming packet has moved on. Thus the exact classification over all unary times is

$$
\text{exactly one detection}
\quad\Longleftrightarrow\quad k=0\ \text{or}\ k^2=1
\quad\Longleftrightarrow\quad C(k)t=0\ \text{or}\ S(k)t=0.
$$

The proof does not decide equality of arbitrary real numbers. It uses constructive separation of k from zero or of 1−k² from zero. A genuine split gives two events even if the second packet arrives after the first capture. If both path energies are equal and positive, the same conclusion follows. An exclusive optical routing would move the question to the origin of that routing.

For a concrete unit input take k = 2, supplies (1,2), optical parameters (2,3) and drive coefficients (1,2). The values below come from exact rational evaluation. The formal theorem proves non-exclusivity for these parameters.

| Quantity | A | B |
| --- | ---: | ---: |
| Incoming amplitude | −3/5 | 4/5 |
| Material amplitude after capture | −12/25 | 12/25 |
| First powered signal | −600/769 | 2400/1201 |
| First supply debit | 360000/591361 | 5760000/1442401 |
| Time index before capture | 1 | 2 |
| State containing the first powered signal | 3 | 4 |

The two positive debits are paid from distinct stores. There is no duplication of optical energy. The equality of the two material energies in this example is incidental. The general proof needs no such equality.

## What an intervention can change

Consider two initial states and allow the entire A detector law to differ between them. Hold the splitter and B law fixed. Require equal upstream A light at indices 1 and beyond, equal B light and incoming line histories, and equal initial B material and supply readings. At every time the newly written B line and outgoing optical readings agree. This follows by induction from the actual shift and rotation identities. A change to the A mouth alone is allowed. A change at the shared source is excluded. No equality of past outgoing records is assumed. The result is a deterministic statement about this directed apparatus. It gives no general probability law for arbitrary interventions on Ω.

## Sensitivity at fixed contact parameters

The following estimate is analytic. It is not part of the kernel result. At fixed optical input the difference between two initial material amplitudes evolves as C(h) to the power n times the initial difference. Write ρ = |C(h)|. For h apart from zero, ρ < 1. The rotation distance is

$$
\|R(z)-R(w)\|=\frac{2|z-w|}{\sqrt{(1+z^2)(1+w^2)}}.
$$

For a comparison trajectory whose incoming supply-line pair has norm bounded by D, apply the triangle inequality at each update. The absolute difference in the signal written at update N, numbered from one, is at most

$$
|\Delta r_0|+\sum_{j=0}^{N-1}|\Delta b_j|
+2D |g| |\Delta m_0|\frac{1-\rho^N}{1-\rho}.
$$

This bound covers initial material offsets and incoming line disturbances at unchanged optical history and unchanged parameters. It does not compare different transfer laws. An arbitrarily small initial offset can invalidate the exact empty-mode condition in the event definition. Continuity of amplitudes therefore does not imply stability of this count. Ratios near a vanishing denominator also require separate bounds.

For the previously matched quiet contact the first amplitude is 2rt/(1+t²), with slope 2r at zero. Its absolute value peaks at |t| = 1 and decreases beyond that value. Equal full participating histories at identical contacts keep both sets of readings equal. Unequal construction can break that symmetry. Neither observation supplies a quantization law.

## Scope

These results concern a specific autonomous map, a specific initial family and an explicit energetic criterion. They do not exclude other dynamics on Ω. The contact strengths, splitter, path lengths, absence of initial noise and assignment of a material mode remain modeling choices. No charge observable, indivisible absorption unit, microscopic detector ensemble or event probabilities have been derived. To explain a unique response with both optical paths populated, one of the conditions behind the independent local transfers must change. The missing physical step is to derive such a restriction on reachable preparations or on absorption from a more fundamental dynamics.

## Joint changes of contact and initial state

The absolute difference estimate extends to detuned contacts in this directed model. Denote the two sets of parameters by h,g and H,G, and write L and M for the comparison light and material histories. Take differences as the first trajectory minus the comparison trajectory. From the optical row,

$$
|\Delta m_{j+1}|\le |C(h)| |\Delta m_j|+|S(h)| |\Delta l_j|
+2|h-H|\sqrt{L_j^2+M_j^2}.
$$

The rotation distance bounds the last term. Sum the geometric response over the observed interval. The sum of material differences up to N−1 is bounded by the initial absolute material difference plus the sum of the two forcing terms, all divided by 1−|C(h)|. The signal estimate above then uses

$$
2D\sum_{j<N}\left(|g| |\Delta m_j| + |g-G| |M_j|\right)
$$

in place of its last term. This regrouping includes the mixed product because g is the perturbed coefficient. For a finite optical pulse and both optical couplings apart from zero, the comparison material tail is absolutely summable. With summable incoming disturbances these bounds are uniform in N. They can be large near a degenerate contact. They do not address recirculation from the outputs back into the inputs.

For the unit example, increase A's h and g together by δ. Independently add δ to its initial material amplitude and send a disturbance of amplitude δ to its signal line at the third update. For an observable F subtract the two individual changes from their combined change. The entries are maxima of absolute differences over twelve updates. Arithmetic is rational until the final decimal display.

| δ | Signal change | Mixed signal term | Energy change | Mixed energy term |
| --- | ---: | ---: | ---: | ---: |
| 0.1 | 0.217370 | 0.019350 | 0.147712 | 0.017759 |
| 0.01 | 0.020198 | 0.00019994 | 0.010578 | 0.00008442 |
| 0.001 | 0.002002 | 0.00000200 | 0.001018 | 0.000000861 |

The same finite differences across disjoint detector changes vanish exactly for each local reading in these tests. Delaying the optical input by one to four shifts delays both responses. Moving only the B splitter coordinate that many shifts farther upstream delays only B. These are separate sparse calculations. No continuous time or return path is added.
