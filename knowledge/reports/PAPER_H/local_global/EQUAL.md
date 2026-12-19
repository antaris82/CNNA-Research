# The same initial energy and read still leave different futures

[EqualEnergyDraft.lean](EqualEnergyDraft.lean) imports [ExactStrideDraft.lean](ExactStrideDraft.lean). The four public results have the prefix `LocalStar.Rootless.EqualEnergy.`.

## One pair of preparations for every positive stride

Fix any native R249 adjacent pair with base $a$, deeper anchor $d$ and unit mode $v$. Write $P=P_a$, $R_a=2P-I$, $W=R_aR_d$ and $k=2\lambda-1$. The two preparations in `equal_energy` are

$$
x=R_d v,\qquad y=Wv=R_a x.
$$

Both have exactly unit total energy. They have the same **nonzero** projected vector $Px=Py=kv$. Equivalently, $x=kv+h$ and $y=kv-h$ where $Ph=0$. They differ by the sign of the hidden component. Its energy also agrees by Pythagoras. Neither the anchors nor the initial states depend on the sampling interval.

For **every** positive integer $m$ the theorem proves

$$
E(PW^m x)\ne E(PW^m y).
$$

This distinguishes even a quadratic read insensitive to a common sign. The result `no_energy_predictor` rules out a deterministic function of the full current regional vector and total energy predicting the next regional energy for all preparations with a nonzero read. It holds for every fixed positive stride, including every positive number of double steps. The full response is reversible and energy preserving throughout.

## How doubling the stride proves the claim

Reflection reverses the word, $R_a W^m=W^{-m}R_a$. The private lemma `cross` combines this fact with the pairing identity for the projection,

$$
2B(PW^m u,PW^m w)-B(u,w)=B(W^{2m}u,R_a w).
$$

Assume equal projected energies after $m$ steps for $x$ and $R_a x$. Their midpoint is $w=Px$. Bilinearity then gives $B(PW^m x,PW^m w)=B(PW^m w,PW^m w)$. Apply the displayed identity to $(x,w)$ and $(w,w)$. Since $R_a w=w$ and $B(x,w)=B(w,w)$, the public lemma `equal_forces_double` yields

$$
B(w,PW^{2m}x)=B(w,PW^{2m}w).
$$

Now $w=kv$. The exact vector difference from [the stride reduction](STRIDE.md) makes the difference of these pairings equal to $k(1-k^2)S_{2m-1}(2k)$, as $E(v)=1$. All three factors are nonzero. The strict mode bounds exclude $k^2=1$. The native theorem `LocalStar.Rootless.ExactStride.coefficient_nonzero` at index one excludes $k=0$, and at index $2m-1$ excludes the last zero. The public `angle_split` performs this argument under the explicit nonvanishing assumptions. The specialization `equal_energy` discharges them for R249.

The inequality is exact at each finite stride. It gives no uniform lower bound on the signal, no asymptotic separation theorem and no stochastic outcome selection. Both preparations are genuine vectors of the full completion. A proposed restriction on physically preparable vectors would need a separate reachability test.

## Verification

The module compiled locally under Lean 4.35.0 using one worker after local builds of the grid and exact-stride dependencies. The command `leanchecker -v EqualEnergyDraft` succeeded. All four public theorems reported only `propext` and `Quot.sound` under `#print axioms`.
