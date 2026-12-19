# A change of visibility at one actual Ω child

[StarOverlapDraft.lean](StarOverlapDraft.lean) works in `OmegaHaarNamedEnergyCompletion o`. The direct imports are `Phase3_0050.EdgeProfiles` and `RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport`. All draft identifiers below have the prefix `LocalStar.Rootless.StarOverlap.` and all cited native theorem names have the prefix `LocalStar.Rootless.`.

## Fixed carrier and changing view

Let $p=b+2$, $q=d+2$, $b\le d$, $c<p$, and $v=o\cdot c$. Write $w=\mathrm{r249Eta}(o,b,[c])$ and let $D$ be the sector reminimization at $(v,d)$. For $i<q$, `childMode` is the root evaluation mode $w_i$ at $(v,d)$ rebased from $v$ to $o$. These operations put both factors of `cross`, $s_i=\langle w,w_i\rangle$, on one carrier. The order of the labels determines the inclusion of the old $p$ children. No passage of time is used.

`edge_projection` projects a root unit edge onto the corresponding sector. The proof tests the projected edge against all balanced blocks. `block_root` evaluates the root test by `r248_mode_path`. `block_off` uses omission of the root edge in the descendant cone. Then `r249_zero_of_block_orth` identifies the vector in the sector. By self-adjointness, preservation of edge drops and `r252_rebase_pair`, `edge_read` gives for **every** $x$ on the carrier and every root $v$

$$
\operatorname{drop}_{(v,i)}(Dx)=-(1-1/q)\langle x,w_i\rangle .
$$

This formula reads the reminimized drop. Reading the raw drop on $x$ would give zero for an omitted child of the original $p$-sector.

## Individual overlap and collective projection

Applying `p3az_pure_edge_closed` and `p3az_root_extra_edge` to $Dw$ gives `cross_old` and `cross_fresh`. With $\rho=(p-1)/p$ and $\lambda=\mathrm{r248CEnergy}(b,d)$ the results are

$$
s_i=\begin{cases}
\lambda=\dfrac{(p-1)(q-p)}{p^2(q-1)}&i<p,\\[4pt]
-\mathrm{r248Constant}(b,d)=-\dfrac{\rho}{q-1}&p\le i<q.
\end{cases}
$$

For $i<p\le j<q$, `square_ratio` gives $p^2s_i^2=(q-p)^2s_j^2$. The new-to-old ratio is therefore $p^2/(q-p)^2$, using strict positivity from `r249C_energy_pos` when $q>p$. At $q=2p$ the magnitudes match and the signs differ. The directions are nonorthogonal, so these numbers alone cannot define probabilities for mutually exclusive events.

Let $U=\sum_{i<p} w_i$ and $V=(\rho/p)U$. These are the finite vectors `oldSum` and `visible`. Write $W$ for the span of all $q$ evaluation modes. `gram`, `old_row`, `fresh_row` and `sum_norm` compute the two rows of pairings with $U$ and its norm. The resulting statements are

$$
\|U\|^2=\frac{p(q-p)}{q-1},\qquad
\langle Dw-V,w_j\rangle=0\quad(j<q),\qquad
\|V\|^2=\rho\|Dw\|^2.
$$

`residual_orthogonal` and `visible_fraction` prove the last two identities. Since $V$ is explicitly a linear combination in $W$, these are the orthogonal projection equations. The energy comparison uses `p3d_actual_projection_profile` and `r249_profile_self`. It also holds at $q=p$, where $Dw=0$ and division by its norm is unavailable. For $q>p$ the squared projected length of $Dw/\|Dw\|$ is independent of the width $q-p$.

## Response below the child

[CrossCouplingDraft.lean](CrossCouplingDraft.lean) imports `StarOverlapDraft`. The identifiers in this section have the prefix `LocalStar.Rootless.CrossCoupling.` Take a third finite view $m\ge q$ and let $F_i$ be reminimization at $v\cdot i$ with arity $m$. Define $\rho_a=(a-1)/a$, $\lambda_{a,b}=(a-1)(b-a)/(a^2(b-1))$ and $\mu=q^{-1}(1-(q-1)/(m-1))$. For $f_i=\langle w,F_iw_i\rangle$, `old_closed` and `fresh` prove

$$
f_i=\begin{cases}
(\rho_p/p)\,\mu & i<p,\\
0 & p\le i<q.
\end{cases}
$$

The proof uses `pair_zero`. A vector with zero drops on every selected $p$-edge pairs to zero with $w$. Each finite cross sum vanishes by omission of the other edges, and `omegaHaarCompletion_pair_converges` passes the equality to the completion. For a newly visible child, `member` excludes every old path from the child cone. For an old child, let $Z_{p,a}$ be the R249 profile with the two letters $[i,c]$ at target arity $a$. The vector

$$
\rho_p F_i w_i-\rho_q(Z_{p,m}-Z_{p,q})
$$

has zero drops on all selected $p$-edges. Outside the child cone all three profiles vanish in edge coordinates. Inside, `pure` reduces the difference to cancellation of the common $p$-decay. This is a restricted edge identity. No vector equality on all of Ω is needed. The native ancestor pairing then yields `old`,

$$
\rho_p f_i=(\rho_q/p)(\lambda_{p,m}-\lambda_{p,q}).
$$

The scalar identities `split`, `delta` and `scalar` give the displayed closed form. In particular at $q=2p$ and $m>q$, equal squared overlaps with the visible modes coexist with unequal subsequent projected readings.

## Scope of verification

The 22 theorems in the first draft and 12 in the second compiled with Lean 4.35.0. Separate `#print axioms` queries for every theorem reported subsets of `propext` and `Quot.sound`. These are exact static identities for arbitrary finite views on the completion. Construction of a joint evolution, a common clock or a rule selecting measurement outcomes requires further arguments.
