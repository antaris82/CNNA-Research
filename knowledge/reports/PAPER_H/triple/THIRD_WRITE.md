# A third site can flip both preview bits

[ThirdWriteDraft.lean](ThirdWriteDraft.lean) · [Earlier four preparations](../coupling/MUTUAL.md) · [Restriction on larger views](RISE_WRITE.md)

Use the actual chain $p,v=p\cdot i,w=v\cdot0$ at the old child of the middle site. Let $U=W(p;2,3)$, $V=W(v;3,9)$ in the notation of the earlier experiment. The comparison pin is $p$. All three operations act on the same named Ω energy completion. The reference $z$ already present in those four preparations is the unit **binary root contrast at $w$**, rebased to $p$. Write
$$
x_{ab}=z+(2a-1)R+(2b-1)Q
$$
using the original $R$ and $Q$. The third operation in this section is
$$
C=W(w;2,2).
$$
It is one native turn with equal widths. Its use revisits a smaller view. Neither a strictly increasing third pair nor a cofinal refinement is assumed.

## A protected signed reading with an explicit writer

For every input $x$ the native result `ref_safe` gives
$$
\langle z,Ux\rangle=\langle z,Vx\rangle=\langle z,x\rangle,\qquad
\langle z,Cx\rangle=-\langle z,x\rangle .
$$
The first two equalities use the earlier exact fixation of $z$. For the third, at $w$ the width-two child sum is contained in the binary base projection. Compression on $z$ has gain zero at equal widths, so the child sum kills $z$ while the base fixes it. The two reflections in sequence send it to $-z$ (`narrow_zero`, `reverse_ref` and `write_ref`).

Both residuals are in the kernel of the binary base at $w$. Indeed $R$ is killed by the ternary projection at $v$ and $Q$ by the binary projection at $p$. The binary cut at $w$ is nested in both, using the old label 0. Both reflections negate each residual, so their product fixes it (`passive`, `write_R` and `write_Q`). This is an exact change of the relative sign of the reference. In particular $\langle z,x_{ab}\rangle=1$ before the operation.

## Reading the result

The theorem `write_prep` gives
$$
Cx_{ab}=-x_{1-a,1-b}.
$$
Each original one-turn preview squared is invariant under negating the whole preparation (`up_neg` and `down_neg`). Therefore both preview readings after $C$ equal those at $x_{1-a,1-b}$ (`flips`). By `MutualRead.on_off` each formerly positive signal vanishes and each absent one becomes positive. The same complementation holds for a fixed reversal of either controller polarity. Equality of previews up to global sign does not identify the two vectors on the original real carrier.

The signed reading records the parity of the number of third writes. It is not changed by either original site acting alone, even for an indefinitely repeated sequence interpreted through its finite prefixes. Thus an autonomous memory of **which** of the two acted last does not follow. Further use of $C$ requires a decision rule. In particular, if only the two squared previews are accessible, the overall sign itself is unavailable. The [single-copy measurement obstruction](../coupling/DETECTOR.md) remains relevant.
