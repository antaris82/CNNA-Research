# Exact closure at sampled times

[StarSamplingDraft.lean](StarSamplingDraft.lean) · namespace `LocalStar.Rootless.StarSampling`

Fix a node, actual arities $2\le q<m$, its projection $D$ at arity $q$ and the sum $E$ of the $q$ admitted child projections at arity $m$. Let $W=(2D-I)(2E-I)$. A **turn** is one application of $W$. Write $\mu=(m-q)/(q(m-1))$. The theorem `classification` on the real named Ω completion $H$ is

$$
\boxed{\quad (\exists L:H\to H)\ (\forall x\in H)\ DW^r x=L(Dx)
\quad\Longleftrightarrow\quad 4\mu=1\ \land\ 3\mid r\quad}\qquad(r\ge 1).
$$

The native positive stride is `TreeN.succ n`. The two arity parameters in the code are the actual arities minus two. $L$ is unrestricted, and its values outside $DH$ need never be observed. At stride zero the identity works for every arity pair and is excluded from the equivalence.

## Necessity and sufficiency use different evidence

* The [single-contrast test](STARSTRIDE.md) gives an obstruction whenever $C_{r-1}(4\mu-2)$ is nonzero. We have $0<2\mu<1$. Away from $4\mu=1$, the argument $z=4\mu-2$ lies strictly between consecutive integers. The [denominator descent](EXACT.md) applies with $t=2$ or $t=1$. Thus `all_nonresonant` rules out every positive stride for every other gain.
* At $4\mu=1$, $z=-1$. The coefficients start at $1,-1,0$ and repeat with period three. The proofs `three_period`, `zero_only` and `required` use induction on unary paths. The disappearance of this one witness alone does not close the read.
* The [crossing range](SPAN.md) controls every invisible contribution. The [resonance proof](RESONANCE.md) uses it to show $DW^3x=DW^3(Dx)$ on the whole carrier. Iteration gives all multiples of three. Hence the condition is also sufficient. The same choice $L(y)=DW^3 y$ works as one repeated regional update when sampling every third turn.

The formal enumeration by `arity_iff` explained in [RESONANCE.md](RESONANCE.md) leaves $(2,3)$ and $(3,9)$. For the doubled word $W^2$ the condition on the number of rounds is again divisibility by three, since three is coprime to two. The closed parent prediction at these times need not resolve intermediate transfers. The statement says nothing about a compulsory waiting time or about the separate compound word in [LIMITS.md](LIMITS.md).

For an exact independent check in one active plane, [sampling.py](controls/sampling.py) uses the metric $\operatorname{diag}(\mu,1-\mu)$, coordinate projection $D$ and the projection onto $(1,1)$. It multiplies the rational reflection matrices and tests the upper right entry directly, without calling the recurrence. It also checks equal-energy preparations for adjacent angles. The full-space sufficiency requires the additional range proof.
