# Finite wave packets and the timing of two contacts

## Reflection depends on the drive

For the unmodified connection a constant drive gives zero stationary reflection, while a drive reversing sign in every round trip gives a steady reflected amplitude of −24/25 times the instantaneous drive. These are the algebraic resonant and antiresonant responses of one Fabry–Pérot model. A separate reflection on the return interchanges them. The comparison concerns the recurrence. No physical frequency scale has been inferred.

The contacts have $c=-3/4$, $d=7/32$ and internal weight $w=7/64$. For fresh external amplitude $a$, internal amplitude $b$ and silent opposite input, the outputs are

$$
y=ca+db,\quad v=cb-2a,\quad z=dv,\quad b'=cv.
$$

The matching of the two ends uses global rank-one reflections on the energy completion. The shift between them is reversible. Changing the signs of both physical legs preserves y and the return but reverses z. Relabeling coordinates consistently leaves the physical experiment unchanged.

For constant unit drive the stationary load is $24/7$. For alternating unit drive the initial steady load is $-24/25$. Starting instead at zero load gives $y_0=-3/4$ and $b_1=3/2$. The next reading is $-27/64$ for a repeated positive input and $+69/64$ for a negative input, hence $-69/64$ relative to that second input. In the latter case the energy balance in units of $1/65536$ is

$$
76176+2401+3087=65536+16128.
$$

Stored energy supplies the excess. A zero input admits an amplitude equation only.

## A finite packet on the bilateral shift

Let S denote the shift that delays arrival at the probe by one step. Write $K=S-S^{-1}$ and $E(x)=\langle x,x\rangle$. For every vector in the completion,

$$
E(Kx)+E((S+S^{-1})x)=4E(x).
$$

Take m positive and place m alternating coefficients $a,-a,a,\ldots$ at positions $0,2,4,\ldots,2m-2$, with zeros elsewhere. Interior terms in the sum of the two shifts cancel. The two endpoints give

$$
E(x)=ma^2,\qquad E((S+S^{-1})x)=2a^2,\qquad
E(Kx)=(4m-2)a^2.
$$

For nonzero a the squared gain is $4-2/m$. This yields a sharp supremum by elementary analysis. Each finite packet has a nonzero defect. The argument requires no normalizable plane wave. It does not assert that the dynamics maximizes the gain.

## A counterexample at equal energy and equal gain

Read the unit inlet mode, advance by two inverse shifts and repeat. For x the sampled drive alternates exactly for m cycles. For Sx all these readings vanish, including the next sample. One inverse shift recovers x exactly. The entire delayed signal falls between samples. Both packets have identical energy and identical K energy. Neither the energy nor this spectral criterion determines what the contact reads, even arbitrarily close to the supremum.

For a matched internal load the unmodified two-contact response satisfies $25y_j=-24a_j$ throughout the sampled packet. For an empty initial load the first reading is $ca$. During the packet the signed residual obeys

$$
D_j=(1+c^2)y_j-2ca_j,\qquad D_{j+1}=c^2D_j.
$$

This holds between successive driven samples. Residual energy can remain after the final sample. With the delayed packet and the same empty load, the sampled output and the returned load are both zero at every tested cycle.

## What remains to be derived

The shift and contact maps act on Ω. Their interface here reads a coefficient and prepares a fresh contact state with the returned internal coordinate. This operation omits the outgoing fields. It is not a closed energy-preserving evolution of the combined source, rail, contacts and records. The drive packet, sampling interval and alignment are specified. The number of shifts between the contacts is arbitrary and independent of the two-step sampling rule.

Squaring either orientation of a quarter turn gives the same minus sign. Composing with its inverse gives a plus sign. Identifying the global complex structure with a contact transformation would still require a transport law and a timing rule. The delayed packet tests any proposed rule that uses only translation-invariant spectral data. A joint coupling to a clock or a register may distinguish the two alignments.
