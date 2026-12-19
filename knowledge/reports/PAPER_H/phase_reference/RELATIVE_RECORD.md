# A protected sibling read and a reversible relative record

[Native draft](RelativePhaseDraft.lean) · [Earlier binary writer](../triple/THIRD_WRITE.md) · [Earlier request cycle](../triple/RULE.md)

## 1. The reference subspace is forced to be passive for this address set

Keep the native three-site chain $p,v=p\cdot i,w=v\cdot0$ from the linked turns at actual widths $(2,3)$, $(3,9)$ and $(2,2)$ respectively. Introduce the sibling $s=v\cdot1$. Both labels $0,1$ are admitted at the minimal actual width two. Let $P_s$ denote the binary harmonic sector projection at $s$, on the same named energy completion pinned at $p$. Let $r$ be the rebased unit binary contrast at $s$, chosen with the same contrast index $i$ as the earlier unit $z$ at $w$.

The sibling cones are disjoint by the original sector geometry. The corresponding modes are unit and orthogonal (`ref_unit`, `base_ref`, `outside_cut`, `orthogonal`). The choice of sibling uses the specified old site $w$ and the native labels. It does not derive an orientation or preparation from a state-independent variational principle.

Consider an arbitrary finite word $T$ of actual turns with sources in $\{p,v,w\}$ and actual widths $2\leq n\leq m$ in each letter. The widths in different letters may increase or decrease. The code counts from width two, so the corresponding native condition is `admissible TreeN.zero`. All $x$ with $P_sx=x$ obey
$$
Tx=x.
$$

For a turn at $p$ or $v$ the sector at $s$ nests inside both the base and the appropriate admitted child cut. Both reflections fix $x$ (`ancestor`, `upper_fixed`, `middle_fixed`). At $w$ both projection spaces are supported in the cone disjoint from $s$. Both reflections negate $x$, so their product fixes it (`outside_cut`, `passive_two`, `lower_fixed`). Induction on the native word gives `protected_cut`. This proof covers all prefixes regardless of how later words are selected.

The common isometry and self-adjointness of the sector projection give the stronger identity, for **every** $x$,
$$
P_sTx=P_sx.
$$
This is `complete_read`. In particular $\langle r,Tx\rangle=\langle r,x\rangle$ (`conserved_amplitude`). A missing reference projection or reference coefficient remains missing; a nonzero coefficient stays at its initially prepared value. This applies also to words selected by feedback on each actual input, provided their executed letters satisfy the source and width restrictions. There is no attraction of initially distinct protected projections to one preferred reference. Excluding turns rooted at $s$ itself is essential. The proof does not cover an execution that successively activates every site of the tree.

## 2. A relative sign can be written and can be preserved

Use the original named turns
$$
U=W(p;2,3),\qquad V=W(v;3,9),\qquad C=W(w;2,2).
$$
All three fix $r$ by the preceding result. Earlier native theorems establish that $U,V$ fix $z$ while $Cz=-z$. Define
$$
b(x)=\langle r,x\rangle\langle z,x\rangle.
$$
This read is invariant under reversal of the whole real vector $x\mapsto-x$. It records a **relative sign**, the two-point real phase group. It has not been shown invariant under multiplication by arbitrary complex phase in the positive-energy representation of the earlier weighted shift. In particular these native finite-turn operators have not been identified as complex-linear there. The read is quadratic on the original real completion.

Isometry and the action on both test modes give
$$
b(Ux)=b(Vx)=b(x),\qquad b(Cx)=-b(x).
$$
For any finite word over these three turns, the same native read equals its initial value times $(-1)^m$, where $m$ counts occurrences of the writer. This is `read_history` (the recursive word convention is rightmost action first). The magnitude and the zero set are preserved; the sequence cannot select a sign by dissipation.

Take $x_+=r+z$, $x_-=r-z$. These are distinct preparations with $b(x_+)=1, b(x_-)=-1$. Both are individually fixed by $U,V$. The third turn exchanges them, $Cx_+=x_-$ and $Cx_-=x_+$. The common sibling cut sees precisely the same vector $r$ at both preparations (`same_reference`). Thus the cut that stores the reference alone cannot identify the record; reading the relation to the other sector is necessary. A program that stops issuing the third turn after writing stores a relative bit indefinitely against the two original competing responses. Further third turns undo writes. This is conditional storage, with no supplied automatic freeze or event arbitration.

## 3. Two orthogonal record directions, and a negative control

The actual prepared modes satisfy
$$
\langle x_+,x_+\rangle=\langle x_-,x_-\rangle=2,\qquad
\langle x_+,x_-\rangle=0 .
$$
Define the two mathematical interference readings $I_\pm(x)=\langle x_\pm,x\rangle^2$. The full native Gram and squared pairings give:

| Input | $I_+$ | $I_-$ |
|---|---:|---:|
| $r+z$ | 4 | 0 |
| $r-z$ | 0 | 4 |
| $r$ | 1 | 1 |

The first two lines are `prepared_exclusive`, the last is `ambiguous`. The channels are defined by specified test vectors, not derived as an apparatus executing a common native measurement instrument. Normalizing the vectors and imposing the usual projection probability interpretation would assign the two orthogonal preparations to opposite unit-probability outcomes, while $r$ gives equal weights. No such probabilistic or single-run interpretation is needed for the native identities. The stable preparation $r$ is fixed by **all** the three-site admissible words; both signal strengths can therefore remain equal forever without selecting a record. The reference can survive indefinite competition while no intrinsic exclusive event follows.

In particular the finite sign register gives a parity clock only when the writer occurrences are externally counted. The invariant reference does not advance by itself. The common finite-turn alphabet admits arbitrarily long delays with the same pair of reads and permits reversals of the bit, so a continuous physical time or a selected first event cannot be recovered from these readings alone.

## 4. Scope of the proof and replay

The single native draft imports `RiseWriteDraft` and contains 29 explicit public theorems. The direct compilation under Lean 4.35.0, `leanchecker` replay and explicit axiom reports for its 39 user-written declarations succeeded. Every reported axiom list is a subset of `[propext, Quot.sound]`.

The key test to carry forward is a reference in the actually activated part of the tree which remains accessible through the compatible complex structure and survives refinement. Our passive sibling construction proves exact memory protection for a specified active address set. It gives no autonomous reference initialization, all-site protection, positive-energy representation, readout dynamics, or physical measurement-event claim.
