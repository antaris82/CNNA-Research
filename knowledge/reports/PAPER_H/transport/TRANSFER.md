# One turn reaches every selected depth

[EdgeTransferDraft.lean](EdgeTransferDraft.lean) · namespace `LocalStar.Rootless.EdgeTransfer` · [root projection](../local_global/StarOverlapDraft.lean) · [rebased turns](../reactivation/OtherRootDraft.lean)

Fix a comparison pin $p$, a star at $u$ with arities $q=n+2$ and $r=m+2$, and a root edge $e=(u,i)$ with $i<q$. We write $e$ and $f$ for the corresponding orthonormal edge units as well. Put $\rho=1-1/q$. The second arity drops out of the following column of $W=(2D-I)(2E-I)$ because the child sum $E$ annihilates root edges. The results apply in particular to $q\le r$. Changing the comparison pin preserves these pairings.

## Signed entries

In the root pin, `column` and `row` give, against arbitrary tests, the identity
$$
W e=e-2De=e+2\rho w_i,
$$
where $w_i$ is the normalized evaluation contrast of R249. For a different admitted root label $j$, `sibling` gives
$$
\langle We,e_{u,j}\rangle=2\rho/q.
$$
This uses the off-diagonal entry of [G699](../../../../Interfaces/LocalGlobalBridge/Rootless_Global/G699HaarFiniteResponseCommutant.lean).

Now take the first step from $u$ along $i$ and continue with any finite word of admitted labels to a node $v$ at depth $h\ge1$ relative to $u$. Let $f=(v,j)$ with $j<q$. In the native word convention the first label $i$ occurs at the right end. On this branch the pinned potential of $w_i$ at $v$ is $1-q^{-h}$ by `potential`. Its drop on $f$ is $-\rho q^{-h}$ by `profile`. Since $e$ and $f$ are distinct, `descendant`, `strict` and `adjacent` give
$$
\langle We,f\rangle=-2\rho^2 q^{-h}<0,\qquad
\langle We,e_{u\cdot i,j}\rangle=-2\rho^2/q.
$$
Theorem `every_depth` produces such a target at every positive source depth. No statement about excluded labels is needed.

## Consequences for a transport interpretation

By [the limiting comparison](../frustration/GLOBAL.md), the signed half-discrepancy on any fixed edge equals that edge coordinate of the preparation. Compare $e$ and $We$ by this same limiting procedure, holding the turn fixed during each comparison. Theorem `target_gain` proves that the target $f$ starts with zero reading and gains a strictly positive squared reading. By the formula above, this gain in squared half-discrepancy is $4\rho^4 q^{-2h}$. For $q=2$ the two selected edges at $h=1$ gain $1/16$ each. These are native edge readings. A single turn changes arbitrarily distant selected coordinates, so a strict finite range in tree depth per turn fails for this operation. This does not assign a physical propagation speed, an elapsed time or a measured signal to the operation.

The distinction between two limits matters. At a fixed arity, every sufficiently deep selected target has an exponentially small nonzero coefficient. If instead the arity of the turn grows, each fixed descendant coefficient tends to zero. A claim of finite transport in a continuum evolution needs a schedule and a convergence estimate beyond this single-turn result.

## Counting the tail on the input branch

As a separate analytical consequence, at source depth $h\ge1$ there are $q^{h-1}$ selected sources below the chosen first edge and $q$ selected targets per source. Unique ancestry makes the resulting edge set duplicate free. The squared transfer into this shell is therefore $4\rho^4/q^h$. Summing the geometric series over source depths $h\ge H\ge1$ gives $4\rho^3/q^H$. This is a tail on the single selected branch through $i$. It excludes all other first labels. For $q=2$ its value at $H=1$ is $1/4$. The counting and summation in this paragraph are pencil-and-paper consequences of the entry theorem.
