# A finite train of measurements in one laboratory region

Can a detector dispose of stored energy without consulting the result of a measurement? A second question is whether its next internal sign can follow from the same evolution. We separate these questions by comparing two fixed response operations on the same initial state.

## Geometry and observations

All amplitudes belong to one real energy space on Ω. We use a laboratory region rooted at one node with eight available children. A smaller region at that node admits six children. It contains the source inlet, the visible port, a transverse component and the two recording regions. The two remaining children carry a supply and an outlet. Both recording regions have disjoint edge sets. A train of source modes propagates to the port. The construction specifies the geometry of the response regions and the order of transport. It leaves fibre length, propagation speed and microscopic detector structure unspecified.

An individual observation reads the newest pair of register modes. The two records of a given age belong together. After several successful trials both registers may contain energy at different ages.

## Why an exchange is needed

For visible amplitude $x$ and transverse coordinate $t$ the elementary interaction is

$$
e=cx+dt,\qquad t'=-2x+ct,\qquad c=-3/4,\quad d=7/32.
$$

Two runs driven by identical inputs retain a difference $c^j(t_0-\tilde t_0)$ after $j$ interactions. They cannot both reach zero in finitely many steps from different initial values. For the calibrated pair $a=cd$, $u=d(1+2d)$ the two recording amplitudes are

$$
L=\tfrac d2(1+c)(c+t),\qquad R=\tfrac d2(1-c)(c-t).
$$

Exactly one amplitude vanishes only at $t=\pm c$. With $a,u$ fixed and total cell plus source energy fixed to the calibrated value, these are the only two values in this one-coordinate family. Equality of inlet projection, visible projection and total energy alone leaves the sign undetermined. The transverse component carries 32.84 percent of this initial energy. The relevant distinction is a real sign.

Earlier loading constructions produce either sign from a signed input and retain outgoing radiation. A prescribed finite list of records can likewise be written by preparing its incident pulses. Here we start with an empty transverse component and a uniform supply.

The need to remove the residue is visible in the earlier unmodified evolution. Without further input each later emitted pair divides its energy between A and B in the ratio 1 to 49. The reduced recurrence gives the following percentages of the initial energy.

| Initial sign coordinate | A at round two | B at round two | A in the limit | B in the limit |
|---|---:|---:|---:|---:|
| −3/4 | 1.80 | 0 | 3.76 | 96.24 |
| +3/4 | 0 | 88.01 | 0.24 | 99.76 |

A nonzero attenuation leaves both later increments positive. A permanent record of the first observation therefore requires some further mechanism.

## Exchange without a decision about the result

The transverse vector $V$ has squared norm $7/64$. Seven orthogonal unit modes with the same amplitude $t/8$ have precisely the energy of $tV$. The number seven is a convenient representation of this weight. No uniqueness of this choice is assumed.

At each round the same map acts on the whole state.

1. Project onto supply and outlet and separate the apparatus. Within the apparatus the difference between two nested projections isolates the old transverse component $mV$ on the states considered here.
2. Transfer the first supply packet to $V$ and put the old component into seven outlet modes. Advance the remaining supply and the previous outlet by seven elementary transport steps. The exchange preserves the inner product of the three participating parts on the encoded subspace.
3. Reflect the remaining supply about a fixed response region. Apply the protected detector round to the reloaded apparatus. This writes the preceding pair, advances older records and forms the next pair.

The map uses no register test, trial counter or list of outcomes. A separate extension acts as the identity on the exterior of the laboratory for the states studied here.

## What the supply determines

Prepare $n$ copies of the visible pair $(a,u)$ and $7n$ identical supply amplitudes $c/8$. The first packet supplies $c$. The response reflection $2P-I$ about the outlet negates the unread supply because the two regions are disjoint. The next packet therefore supplies $-c$. Iteration gives $(-1)^j c$ for trial $j$, counted from zero. The first pair is written one round later.

| Trial | New amplitude in A | New amplitude in B |
|---|---:|---:|
| Even | −21/512 | 0 |
| Odd | 0 | −147/512 |

After $n+1$ rounds the final pair has been written and the cell is empty. Every subsequent round writes a blank pair. The old records move to greater ages. For every fixed finite set of outlet indices there is a time after which every amplitude in that set vanishes exactly. Energy remains in the full state.

For a control, reflect about the supply itself. The same initial state now retains the sign of each unread packet. The first two results are A and A. Both choices preserve the energy of the prepared states. Geometry and energy conservation alone therefore do not determine the sequence. Alternation follows from a chosen stationary coupling and the initial sign. It supplies neither random outcomes nor a rule for their frequencies in general experiments.

## Remaining assumptions

The uniform background, the choice of reflection, the clocking of the exchange and the calibrated visible pulses are supplied. The incident energy per trial is $49105/262144$ in the reduced normalization. Arbitrarily long finite preparations do not provide an infinite train of that strength at finite energy. Changing $u$ by $\delta$ puts $c^2\delta^2/2$ in the previously dark channel. A theory of robust discrimination would have to explain how the apparatus deals with this leakage. The physical origin of the uniform supply and the selection of a particular response operation remain open.
