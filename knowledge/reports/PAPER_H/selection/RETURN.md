# What selects three turns?

[ParentReturnDraft.lean](ParentReturnDraft.lean) · [RefinementChainDraft.lean](RefinementChainDraft.lean) · [Previous classification](../local_global/SAMPLING.md)

A star has a parent projection $D=P_{u,q}$ and a projection $E$ obtained by summing the child projections of arity $m$ over the $q$ selected labels. Here $2\le q<m$. Use $W=(2D-I)(2E-I)$, so the child reflection acts first. A turn is this entire ordered pair. There is no duration attached to a turn. In the native code both arity indices are shifted down by two.

## Selection by a specified prediction task

Require a single current parent reading to predict that same reading after $r\ge1$ turns for every input in the named real energy completion. The previous classification gives the exact equivalence

$$
\exists L\ \forall x,\quad DW^r x=L(Dx)
\quad\Longleftrightarrow\quad
4\mu=1\ \text{ and }\ 3\mid r,\qquad
\mu=\frac{m-q}{q(m-1)} .
$$

The map $L$ can be nonlinear. Thus three is the shortest positive stride **if** closure is required and possible. Closure also allows every longer multiple of three. The primitive word operation, its order, the current observation, the demand for exact closure and the optional choice of the shortest stride play different roles. Neither adjacency of nodes nor cofinality prescribes that an observer wait until closure. For instance a schedule that increases arity by one at every step cannot make the jump from three directly to nine. The test for [a single child](../local_global/EXACT.md) has a different answer.

## Strengthening the conclusion to a return

The namespace `LocalStar.Rootless.ParentReturn` establishes

$$
DW^3=D\quad(4\mu=1),\qquad L|_{DH}=I|_{DH}
$$

for any closed positive stride in the stated class. This strengthens the earlier factorization $DW^3=DW^3D$. The proof uses the native energy pairing throughout.

1. `root_synthesis` expresses an empty-word R249 block of coefficients $a_i$ summing to zero as the visible combination with coefficients $(1-1/q)a_i$. Test the difference against all balanced blocks. At the empty word use the exact evaluation pairing. All other words give zero. Both sides are fixed by $D$, so `r249_zero_of_block_orth` applies.
2. `block_return` uses the [three-turn return on visible contrasts](PERIOD.md) for this combination. A nonempty address splits at its last list entry in the native convention. The block is fixed by the parent and one admitted child projection. Hence a single turn already fixes it.
3. By self-adjointness of the triple, every pair of $DW^3x-Dx$ with a balanced block vanishes. The difference is in $DH$, so the same separation theorem gives `parent_return`. The proofs `all_returns` and `closed_is_static` iterate this identity and combine it with necessity. The value of $L$ outside $DH$ is unrestricted.

The parent loses information about intermediate motion. Even on the whole carrier six turns suffice for return. Three need not suffice there, as the [sign witness](JOIN.md) demonstrates.

## Can resonant links continue through refinement?

In `LocalStar.Rootless.RefinementChain`, `Accepts` existentially quantifies both a positive stride and a prediction rule. `possibilities` leaves exactly $(2,3)$ and $(3,9)$. The proof `two_links` permits unrelated pins and independent choices of the two rules. It yields the unique chain of two compatible **arity labels** $2\to3\to9$. The theorem `no_chain` forbids a third link. Actual overlap of operators needs a separate [construction](JOIN.md).

For every native `R77CofinalSchedule` the arity index eventually exceeds one. Thus `cofinal_tail` rules out such a link from every sufficiently late stage, for every pin and every larger target. For `p3dotOut` this starts at index two, actual arity four, by `intrinsic_tail`. This use of cofinality concerns the index of the selected view. It does not say the underlying Ω node has only finitely many children. Approximate closure, moving observations and products changing the word are separate tests.
