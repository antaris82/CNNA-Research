# Fixed two-port competition on one native carrier

## Construction and scope

The isolated module `NativeO6ConcurrentDraft.lean` uses the existing paired lateral geometry in `Phase3_0174.GenesisPairedLateralEntry` and the single-contact operator in `Phase3_0212.CL104Outlet`. Its source dependency `NativeO6SeamResponseDraft` supplies the positive squared mixing coefficient. `NativeSamplingMomentDraft` establishes positivity of the survival amplitude. The joint operator is a proposed composition of existing operators. The order and common parameter are chosen once. The result is conditional on this choice.

The structure `Ports` chooses disjoint inlet and outlet children for each of two contacts and a fifth child for their common bank. `fivePorts` realizes this geometry at a node with exactly five children. The contact parameter $b$ governing the rotation coefficients is independent of the structural arity. All operations act on the same named Haar completion. Let $u$ be the common bank mode, $v_{i,j}$ an outgoing mode of age $j$ on arm $i$, and $w_{i,j}$ the corresponding incoming mode. Write $a$ and $\beta$ for the native CL-104 coefficients, with $a>0$, $\beta^2>0$ and $a^2+\beta^2=1$.

Every round applies $G=F_2 F_1$. Each $F_i$ is `ewBridgeOutletStep` with that arm and the common bank. The model uses a fixed order of two contacts, with no phase-dependent scheduling or stopping rule. It has no assumed threshold or event selector. The composition preserves the ambient pairing by `preserved_pair`. The two outlets refer to coexisting degrees of freedom in one state. The two contacts within a round are ordered. No physical simultaneity assumption is needed.

## Arbitrary-state reduction

Take a state $z$. Its present bank amplitude is $d=\langle u,z\rangle$ and its age-zero amplitudes are $x_i=\langle v_{i,0},z\rangle$. For a single contact the two test vectors $u,v_{i,0}$ are sent by the actual CL-104 map to an orthogonal rotation of $u,v_{i,1}$. Pairing with the image of $z$ and inverting this rotation yields the bank and fresh-output reads for every ambient state (`single`). The disjoint arms are spectators during the opposite contact (`cross_read`). Hence `step` gives

$$
d_* = a d-\beta x_1,\qquad
f_1=\beta d + a x_1,\qquad
f_2=\beta d_* + a x_2,\qquad
d'=a d_*-\beta x_2.
$$

Here $f_i=\langle v_{i,1},Gz\rangle$ is a signed fresh amplitude. Earlier outputs shift to greater age, as proved by `retained` and `retained_orbit`. Thus zero fresh amplitude does not erase any earlier stored contribution.

The hypothesis `clean` means both complete incoming ladders have zero reads in $z$. The age-zero slots can initially be populated. After one round both incoming ladders and both age-zero slots have zero reads (`advance_clean`). This property persists. In the source `path p c b z n` denotes $G^{n+1}z$. For every $n\ge0$, the bank after $n+1$ rounds has amplitude $(a^2)^n d'$. The next pair of fresh amplitudes, measured after $n+2$ rounds, is

$$
(f_{1,n+2},f_{2,n+2})=\beta (a^2)^n d' (1,a).
$$

This follows from `future` and `fresh`. Since $a>0$, each later pair vanishes together or has two nonzero components (`no_one_sided_tail`). This theorem covers every starting state satisfying `clean`, including additional ambient coordinates.

## A phase test on the two outgoing ground modes

For $z_y=v_{1,0}+y v_{2,0}$ the bank and both incoming ladders start with zero amplitude. The squared norm is $1+y^2$ (`initial_reads`). The first fresh amplitudes and the residual bank amplitude are

$$
(f_{1,1},f_{2,1})=(a,ay-\beta^2),\qquad d'=-\beta(a+y).
$$

Consequently, for any finite round after the first, each fresh amplitude vanishes exactly when $y=-a$ (`split`, `stop_iff`). Two preparations with matched initial arm energies and opposite relative signs illustrate the effect.

| Relative coefficient | First outward amplitudes | Later fresh amplitudes |
|---|---|---|
| $-a$ | $(a,-1)$ | Both vanish at every later round |
| $+a$ | $(a,a^2-\beta^2)$ | Both are nonzero at every later round |

The results are `phase_stop` and `phase_persists`. In the first row the initial pair survives at increasing ages. The common bank has been exactly depleted. The same operator continues to act forever. The preparation $y=\beta^2/a>0$ yields $(a,0)$ in the first round and two nonzero fresh amplitudes at every later round. The native witness in `temporary_dark` is constructed directly from the rational images of the CL-104 coefficients.

## What this establishes

The lifetime of fresh emission can depend on the relative sign at a matched amplitude ratio. A strictly one-sided flash can also occur. The exact depletion condition controls both later outputs together. Neither effect selects one permanent exclusive record. A nonzero amplitude can become arbitrarily small. The theorems use exact zero and do not assign an operational threshold, a physical click, an event probability, or an intrinsic choice of contact order. Their generalization to continued inlet feeding or to other words is open.
