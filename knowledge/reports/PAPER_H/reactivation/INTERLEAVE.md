# A fixed pair of stars can reveal a discarded component

[InterleaveDraft.lean](InterleaveDraft.lean) · namespace `LocalStar.Rootless.Interleave` · direct imports [JoinedMeanDraft](../selection/JoinedMeanDraft.lean) and [CrossCouplingDraft](../local_global/CrossCouplingDraft.lean).

Fix any pin $p$ and either admitted binary child $i$. Use the actual [joined stars](../selection/JOIN.md) at $p$ and $v=p\cdot i$ with arities $2\to3\to9$. Write $T=W_0^3$, $S=W_1^3$, $M=(T+S)/2$ on the named real energy completion at $p$. As before, $D_1$ is the ternary parent projection and a summand of $E_0$. All vectors at $v$ are transported to $p$. The pair, views and pin stay fixed.

## A new preparation

Let $w_j$ be the ternary unit contrast at $v$ for each of the three admitted labels and $F_j$ the associated arity-nine child projection. Set
$$r=\sum_{j<3} F_jw_j,\qquad X=\mathrm{ffMCSibV}(p,0,i).$$

Here $X$ is the unit binary contrast. The names `branch`, `packet` and `lost` construct the summands, their sum and its transport. The three vectors $D_1F_jw_j$ are the same scalar times $w_j$, hence sum to zero. Each summand is fixed by $E_1$. Consequently

$$D_1r=0,\qquad E_1r=r,\qquad W_1r=Sr=-r.$$

Since $E_0S=E_0$, the sign forces $E_0r=0$. The first triple fixes this kernel, so $Tr=r$ and $Mr=0$. The Lean steps are `vanish`, `collected`, `flip`, `flip_three`, `hidden`, `fixed_first` and `erased`.

## Where the recovered reading comes from

The two old labels contribute $1/16$ each to $\langle X,r\rangle$ by `CrossCoupling.old_closed`. The newly admitted label contributes zero by `CrossCoupling.fresh`. Thus $\langle X,r\rangle=1/8$ by `coupling`, `sigma_exact` and the ternary resonance. Also $D_0D_1X=X/8$ by `picked` and the binary compression scalar. With $E_0r=0$, the first turn gives $W_0r=r-2D_0r$. Hence

$$\langle X,D_1W_0r\rangle=-2\langle D_0D_1X,r\rangle=-1/32.$$

The first triple fixes $W_0r$ and the second triple preserves its $D_1$ projection. This yields exactly the same reading after applying $M$. Theorems `released`, `same_shared`, `recovered` and `calibrated` prove the response and its value, the last in the form $32\,\mathrm{out}=-1$.

The order matters. In `mixed_triple`, $D_1W_0Sr$ and $D_1SW_0r$ have opposite nonzero pairings with $X$. Since $W_1r=-r$, equality of $W_0W_1r$ and $W_1W_0r$ would make $W_0r$ a minus eigenvector of $W_1$ and also of $S$. This contradicts the preceding test. The theorem `interleaving` proves the individual turns differ in these two orders. The [completed triples still commute](../selection/TICKS.md).

## Equal-energy test with a fixed reference

The vectors $r,-r$ have the same energy and zero retained vector. Their recovered readings are opposite. For a test immune to a common sign, take the previously retained unit mode $z$ and form $x_+=z+r$, $x_-=z-r$. Since $z$ lies in $D_1$ and $D_1r=0$, the energies agree. Both retained vectors are $z$. The outputs $b_\pm=MW_0 x_\pm$ satisfy

$$b_+\ne b_-,\qquad b_+\ne-b_-,\qquad
\langle z,b_+\rangle=\langle z,b_-\rangle=1.$$

Thus `no_phase_update` rules out every function of the retained vector and total input energy that predicts $MW_0x$ for every input, even allowing an input-dependent overall real sign. No linearity assumption is imposed.

This experiment evolves the original state before reading it again. Replacing the state by $Mx$ first would give identical inputs for the two preparations. The earlier discarded probe $y$ obeys $W_0y=-y$ and $W_1y=y$ and stays invisible to $M$ under either turn. The new packet shows why this behavior cannot be generalized to the entire kernel. Scheduling, a persistent event and a physical time unit are outside this result.

The isolated module compiled with one Lean worker and passed kernel replay. Inspection of all 39 public theorems found only `propext` and `Quot.sound` in their combined dependencies. No four-dimensional model or continuum identification enters these proofs.
