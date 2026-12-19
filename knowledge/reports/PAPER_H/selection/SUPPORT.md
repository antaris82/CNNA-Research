# Where a three-turn change can survive

[StarSupportDraft.lean](StarSupportDraft.lean) · namespace `LocalStar.Rootless.StarSupport` · direct import [StarPeriodDraft](StarPeriodDraft.lean)

Use the fixed resonant star of [PERIOD.md](PERIOD.md). Write $T=W^3$, with $W=(2D-I)(2E-I)$. In addition to $4\mu=1$, assume $DT=D$ on the entire carrier. This extra premise means the parent reading returns to its initial value. Closure of the form $DT=DTD$ alone would allow a nontrivial parent update.

## Residual

The displacement $r(x)=Tx-x$ satisfies

$$
Dr(x)=0,\qquad Er(x)=r(x),\qquad
E x=0\Longrightarrow Tx=x .
$$

Theorems `residual_zero`, `support` and `fixes_kernel` prove these statements on the actual finite star. To see the mechanism, note that $Wr(x)=r(Wx)$, so every iterate of a displacement is invisible to $D$. On those iterates $W$ acts as $-M$ with $M=2E-I$. The child reflection preserves the pairing and is self-adjoint. Thus $W^2r(x)=r(x)$ by `residual_square`. Since $T^2=I$, we also have $Tr(x)=-r(x)$. Comparing $Tr(x)=Wr(x)$ with $-Mr(x)$ forces $Er(x)=r(x)$. Finally $TE=ET$ makes the displacement of a vector in $\ker E$ belong to $\ker E$ as well, so it vanishes.

## Combining two updates

The theorem `adjacent_abstract` takes three maps $E,A,C$ on one named real energy carrier. The assumptions are

- $E$ is self-adjoint in the pairing.
- $A$ is a self-adjoint involution satisfying $E(Ax-x)=Ax-x$.
- $C$ preserves the pairing, $C^2=I$ and $EC=E$.

For all $x,y$ this gives
$$
\langle x,ACy\rangle-\langle x,Cy\rangle
=\langle Ax-x,Cy\rangle
=\langle Ax-x,y\rangle.
$$

The resulting expression for $\langle x,ACy\rangle$ is symmetric in $x,y$. The two involutions therefore commute and $(AC)^2=I$. The specialization `adjacent` takes $A=T$ and uses the displacement theorem above.

The second update can have a different original pin if it is first transported to this carrier. One must still verify $EC=E$ and the remaining hypotheses for that map. Shared ancestry alone does not establish them. The result concerns completed three-turn updates. It supplies no commutation result for the individual turns or for interleavings within a triple.

The isolated draft compiled with Lean 4.35.0 using one thread and passed module replay. The axiom query for all eight public theorems returned only `propext` and `Quot.sound`.
