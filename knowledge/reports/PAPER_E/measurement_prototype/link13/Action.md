# Action scale on the pilot and emitted packets

Lean 4.35.0. Import `Action13Units`. All results below are in `CNNA.PaperEAction`. The eight modules use the existing pilot, source, lamp, clock and real inner product. They have no Mathlib imports. The references to the continuum comparison below are for interpretation only.

## 1. Which oscillator?

Write $B$ for the real inner product on the completed state space and $E(v)=B(v,v)$ for its quadratic weight. Let $U$ be the response step `PaperEPilot.blade` on the two cuts used by the source pilot. On its port plane, $J$ is the existing normalized cut commutator `omegaHaarSpectralComplex`. With the order of the cuts fixed as in `blade`, let $C$ denote the unnormalized commutator. Put

$$
c=-3/4,\qquad s=\sqrt7/4,\qquad h=\sqrt7/8,\qquad
a(v,w)=\tfrac12 B(Jv,w).
$$

The symbol $h$ denotes a dimensionless coefficient. The definition of $a$ uses the signed area of a triangle in the port plane.

| File | Theorems | Content and domain |
|---|---|---|
| [Action13Plane.lean](Action13Plane.lean) | `primitive`, `isometry`, `intertwines`, `transfer`, `oscillator` | On the R230 witness plane, the coordinate transfer is isometric and intertwines both the original R234 step and the complex structure. It takes the R235 orbit of $(1,0)$ to the pilot. Applying it to `r237_oscillator_iterate` yields $v_{k+2}+v_k=2c v_{k+1}$. The isometry claim is restricted to that plane. |
| [Action13Area.lean](Action13Area.lean) | `h_from_port`, `h_square`, `h_exact`, `comm_eq`, `comm_energy`, `step_pair`, `swept` | $C=hJ$ on the ambient space for these cuts. On the port plane, $B(v,Uv)=cE(v)$, $a(v,Uv)=hE(v)$ and $E(Cv)=h^2 E(v)$, where $h^2=(1-\lambda)\lambda=7/64$ for $\lambda=1/8$. No complex structure on the full apparatus is inferred. |
| [Action13Pilot.lean](Action13Pilot.lean) | `data_eq`, `live_oscillator`, `live_response`, `lamp_law`, `accumulated` | In the coupled run with $n$ prepared contacts, $v_k$ is the actual monitor data. For $k<n$, $E(v_k)=1$ and $a(v_k,v_{k+1})=h$. For $k+2\le n$, the oscillator equation holds. The sum over $d$ steps from $i$ is $dh$ when $i+d\le n$. These facts require no gain margin. |

For port coordinates $(x_k,y_k)$ the actual lamp reading is the existing fractional release function evaluated at

$$
K y_k(2h x_k+c y_k).
$$

Consequently the pilot fixes the input to the lamp. The response function, initial unit pilot and choice of cuts remain part of the apparatus. A constant area per turn does not imply a full record per turn.

## 2. Two distinct uses of a clock

Take any previously defined `PaperESource.Machine` with its angle and charge hypotheses, any source vector $q$, and the pilot monitor with the prescribed finite supply. For the statements about full contacts below assume $K\ge\operatorname{ofQ}(\texttt{gain}(n))$ from `Pilot12Gain`. Indices are zero-based. The source event is the full lamp transition at contact $i$, stamped in the state at $i+1$. The word “event” in this section refers to that transition.

| File | Theorems | Content and domain |
|---|---|---|
| [Action13Packets.lean](Action13Packets.lean) | `row_eq`, `packet`, `stamped` | A tape row at a full source event has the direction indexed by the number of earlier events. Map two consecutive rows into the port by the existing coordinate chart. Their triangle has area $h\lVert q\rVert^2$. For any two events at $i$ and $i+d$, the sum $A$ of the actual pilot triangles between their stamps is $dh$. In every admitted Lorentz frame, $A^2=h^2\,\mathrm{interval}(Z_i,Z_{i+d})$ with the existing time-axis embedding and unit model tick. |
| [Action13Windows.lean](Action13Windows.lean) | `valid`, `test_iff`, `gaps` | The signed binary rotor from `BinaryPort` certifies the required signs at 4, 8 and 12. The spacing and return theorems give successive positive cuts at 4, 8 and 13, with no others between them. |
| [Action13Clock.lean](Action13Clock.lean) | `time_eq`, `three_events`, `comparison`, `interarrival_obstruction` | When $n\ge14$ the corresponding full transitions have elapsed times $4\tau$ and $5\tau$ for pilot time unit $\tau$. No constants $\varepsilon>0$, $\tau>0$ and common conversion $\alpha$ can satisfy $\varepsilon\,\Delta t=\alpha\,a(\text{row}_i,\text{row}_j)$ for all successive events. Cancelling the two equal right sides forces $4=5$. |

The two intervals compare equal packet rotations with different numbers of pilot turns. This rules out identifying a random or variable waiting time with one fixed packet period under that energy prescription. The result concerns the model source. It does not identify a pump period, optical carrier frequency or laboratory herald.

### Reproducible sign and gain check

This independent rational calculation writes the pilot as $(x,\sqrt7\,y)$. It gives the first three positive stimuli and the least gain for the first 14 contacts. The Lean proof of the intervals uses the signed binary rotor and does not rely on this calculation.

```python
from fractions import Fraction as F

x, y = F(1), F(0)
hits = {}
for k in range(14):
    X, Y = (-3*x - 7*y)/4, (x - 3*y)/4
    assert x*x + 7*y*y == 1
    assert x*Y - y*X == F(1, 4)
    assert x*X + 7*y*Y == F(-3, 4)
    if y*Y > 0:
        hits[k] = 7*y*Y
    x, y = X, Y
assert hits == {4: F(231, 2048), 8: F(55335, 524288), 13: F(10030839, 536870912)}
assert max(1/u for u in hits.values()) == F(536870912, 10030839)
```

## 3. What calibration can supply

Use $\varepsilon$ for the energy assigned to a unit pilot weight, $\tau$ for seconds per pilot turn, and $\alpha$ for action per unit of signed area. These are external unit assignments. The comparison tests whether the integrated energy of a constant unit pilot can be represented by its accumulated area.

| File | Theorems | Content and domain |
|---|---|---|
| [Action13Scale.lean](Action13Scale.lean) | `calibrated`, `action_units`, `freedom`, `fixed_action` | For two distinct source events, $\varepsilon\Delta t=\alpha A$ holds exactly when $\varepsilon\tau=\alpha h$. At any fixed positive $\tau$, each positive $\varepsilon$ has its own unique positive $\alpha$. Specifying $\alpha$ as well fixes $\varepsilon$. |
| [Action13Scale.lean](Action13Scale.lean) | `amplitude`, `below` | On the same port, input $(b,0)$ has weight $b^2$ and area $hb^2$ for the next turn. The explicit $b=1/2$ gives $0<h/4<h$. This test varies the input. It makes no claim that the original gain or trigger sequence survives that change. |
| [Action13Units.lean](Action13Units.lean) | `separate`, `distinct`, `dilation` | Let $\sigma$ denote the time per receiver step and define a length $L=v\sigma d$ conditional on a speed $v$ and a path count $d$. The pilot identity alone allows $\sigma$ to vary. For any positive $\gamma$, scaling $\tau,\sigma$ by $\gamma$ and $\varepsilon$ by $1/\gamma$ preserves $\varepsilon\tau$, $\sigma/\tau$ and $\varepsilon L$ while $L$ scales by $\gamma$. The path count and speed assignment are inputs to this unit statement. |

Assigning 1 ns to a particular pilot turn fixes only $\tau$. Applying that calibration to a receiver tick additionally requires a comparison of the two clocks. Assigning the same duration to a coincidence gate would require identifying the gate with that turn. A change of physical units is distinct from changing a path count or an input amplitude.

## 4. Relation to the earlier oscillator and the scope of the result

The [R237 discrete equation](https://github.com/antaris82/CNNA-Research/blob/041b2b91b5592f0ec2f6ca3a065031e3e9a29e7b/PHASE_II/RESEARCH_R237_GENESIS_DYNAMICS/R237_DiscreteMotion.lean#L85-L106) enters the proof directly. The earlier [continuum comparison](https://github.com/antaris82/CNNA-Research/blob/041b2b91b5592f0ec2f6ca3a065031e3e9a29e7b/CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilSemiclassicalOscillator.lean#L12-L58) uses the positive quantity $\mathrm{chord}(b)/4$ with the same squared defect $(1-\lambda_b)\lambda_b$. Its binary value agrees algebraically with the coefficient here. The earlier Mathlib limit varies arity. The present theorem keeps the binary cuts fixed. [Paper H, §1](https://github.com/antaris82/CNNA-Research/blob/041b2b91b5592f0ec2f6ca3a065031e3e9a29e7b/knowledge/reports/PAPER_H/OSCILLATOR.md) identifies the separate prescription required to scale a finite ladder, and [Cuts](https://github.com/antaris82/CNNA-Research/blob/041b2b91b5592f0ec2f6ca3a065031e3e9a29e7b/knowledge/reports/PAPER_H/CUTS.md) separates clock resolution from a dimensional constant.

The coefficient $h$ measures the signed area of a single polygonal step of the unit pilot. Even for a continuously interpolated unit circle a sector would have area $\theta/2$, whereas the triangle has area $\sin(\theta)/2$. The discrete step determines the sine and cosine of a phase, leaving the lift of the angle modulo $2\pi$ unspecified. A physical frequency requires a clock assignment and a choice or derivation of the continuous generator. Interpreting a measured signal as a photon also requires a radiation state and a detector model.

An identification with a quantum of action would require independently fixed energy and time units, a derivation relating this area to physical action, and a reason that the relevant excitations have a common discrete action increment across preparations and instruments. It would also require fixing the convention for cycles versus radians before comparing with Planck's constant. The amplitude test excludes a smallest positive triangle area on the unrestricted port. It leaves open a discrete spectrum on a separately justified set of physical states.
