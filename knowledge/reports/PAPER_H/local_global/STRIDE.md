# Fixed sampling intervals on the native response orbit

[VisibleStrideDraft.lean](VisibleStrideDraft.lean) imports only [RegionalRigidityDraft.lean](RegionalRigidityDraft.lean). The new declarations have the prefix `LocalStar.Rootless.VisibleStride.`. The ambient space, the two fixed anchors and the real pairing are those of [the regional analysis](RIGIDITY.md).

## The same preparations work across the orbit

Let $W=R_aR_d$ and $P=P_a$. A stride counts copies of $W$. Every positive stride has the form $n+1$ for a native unary index $n$. In particular, sampling every $m$ copies of the double step $W^2$ uses stride $2m$ and index $2m-1$ when $m$ is positive.

Take a mode $v$ with $Pv=v$ and $P P_d v=\lambda v$. Put $k=2\lambda-1$, $x=R_d v$ and $y=kv$. The theorem `same_input` gives $P x=P y$. The theorem `stride_difference` proves the exact vector identity

$$
P W^{n+1}x-P W^{n+1}y=(1-k^2) S_n(2k) v.
$$

Here `slope` computes $k$ from $\lambda$ and `coeff z n` computes $S_n(z)$. The public lemmas `coeff_zero`, `coeff_one` and `coeff_next` give

$$
S_0(z)=1,\qquad S_1(z)=z,\qquad S_{n+2}(z)=zS_{n+1}(z)-S_n(z).
$$

The proof first moves the difference through the actual `LocalStar.Rootless.omegaHaarCompletion_responseIterate` by pairing invariance and its inverse from G565. The two successive reads of $x-y$ start at $(0,(1-k^2)v)$. On multiples of $v$, the closed update from `LocalStar.Rootless.RegionalRigidity.one_update` takes consecutive coefficients $(u,w)$ to $(w,2kw-u)$. The private lemma `orbit` follows by induction. This proof uses neither a continuum approximation nor a choice of rotation angle.

## What the nonzero condition decides

`stride_obstruction` further assumes $E(v)=1$, $0<\lambda<1$ and $S_n(2k)\ne0$. Pairing the displayed identity with $v$ shows that no map $L$ can satisfy $P W^{n+1}u=L(Pu)$ for every complete input $u$. This includes nonlinear prediction rules. No equal-total-energy or common-preparation assumption is made on $x,y$.

`adjacent_stride p b c n hc` instantiates the result on every native R249 adjacent pair. The sole extra proof argument `hc` is the nonvanishing of the recurrence coefficient at $2k$, with the exact native $\lambda$ for $b$ and its successor at depth one. This module separates the dynamical reduction from that arithmetic proof. For a general angle, a vanishing coefficient merely means that the present two preparations no longer distinguish this sampled read. It would take a separate argument to establish closure for all inputs.

## Local verification

The draft compiled under Lean 4.35.0 using one worker and passed `leanchecker -v VisibleStrideDraft`. The three public recurrence lemmas reported only `Quot.sound` under `#print axioms`. The other four public theorems reported only `propext` and `Quot.sound`.
