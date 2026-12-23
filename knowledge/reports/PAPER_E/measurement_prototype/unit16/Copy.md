# A dedicated marker before the signal

Import `Unit16FCopy` in namespace `CNNA.PaperEUnit.Cascade`. Here the leading position is already a marker. Its preparation must be justified separately. The following construction works for arbitrary complex branches $x_0,x_1$, each carrying the signal and the full target.

[Pad](Unit16FPad.lean) embeds the input isometrically by inserting $n$ fixed Ready positions between the first marker and the signal. Then $n$ controlled nearest-neighbour exchanges act on the marker positions alone. The reverse sequence inverts this complex-linear unitary on the entire enlarged bank (`copy_iso`). No terminal scan is applied. The exact action on the prepared subspace is `spread_route`,

$$
|0\rangle |0^n\rangle x_0 + |1\rangle |0^n\rangle x_1
\longmapsto
|0^{n+1}\rangle x_0 + |1^{n+1}\rangle x_1.
$$

[Spread](Unit16FSpread.lean) proves that each marker selector returns the same subvector (`copy_branch`). Every individual and pairwise weight equals $W(x_1)=\operatorname{Re}\langle x_1,x_1\rangle/2$. Position $n+1$ carries the original signal. Its selector passes through this operation (`copy_signal`) and is excluded from all marker sums.

[Copy](Unit16FCopy.lean) uses the local aperture and complementary weights established in [Cascade](Cascade.md). With $z$ the padded input and $y$ the output, `copy_gain`, `copy_debit` and `copy_balance` give

$$
L(y)=(n+1)W(x_1),\qquad
L(y)+R(y)=W(x_1)+R(z)=(n+1)\operatorname{Re}\langle y,y\rangle.
$$

Only $nW(x_1)$ is newly transferred during these exchanges. The first marker already contributed $W(x_1)$ on entry. If it was initially blank, its separate write operation must enter the budget. At $n=0$ the network is the identity. Additive response here counts correlated readings and preserves the joint norm.
