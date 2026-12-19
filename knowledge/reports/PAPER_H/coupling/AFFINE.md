# The controlled updates fail the affine extension test

[Native draft](AffineReadDraft.lean) · [Four preparations and decision rules](MUTUAL.md)

Reversibility on the four preparations does not suffice for a common linear evolution. For every choice of the two test polarities, no affine map on the same real energy completion agrees with one simultaneous round, one upper-first sweep or one lower-first sweep on all four preparations.

## The equality lost by both forward rules

The inputs satisfy the parallelogram identity

$$
x_{00}+x_{11}=x_{01}+x_{10}=2z .
$$

Any candidate $F(x)=w+Lx$ with additive $L$ must preserve equality of these sums. In both forward rules the second output bit is $b\oplus a\oplus c$, independent of the lower polarity $d$. Hence the two images on the left have second bit $c$ and the two on the right have second bit $1-c$.

Apply the fixed additive map $MV$ to the proposed equality of output sums. The [lower preview](MutualReadDraft.lean) ignores the first bit, so the proposed equality now reads

$$
2(z+s_c v)=2(z-s_c v).
$$

This contradicts $E(v)>0$. The native proof cancels the duplicated vectors and uses the distinct squared reads. It covers **any** update with this second-bit dependence and arbitrary first bit, provided the outputs belong to the same four-state set (`parity_obstruction`). For the reverse sweep, its square agrees with the forward sweep on that set. Preservation of equal sums is closed under composition, so the reverse sweep also fails.

## Scope for a global evolution

The obstruction already holds at one common sampling time. It also excludes fixed affine encoding, linear propagation and fixed affine decoding that reproduce these four vector outputs exactly, since that composition would be affine. Conditional block selection can create a nonlinear map even when every available block is linear. A three-cycle of such a map supplies no global linear generator.

The proof concerns exact equality of vectors on the specified carrier. It does not address state-dependent stopping times, nonlinear encodings into a larger system, equality only up to phase, dynamics of density operators or weaker observations that discard the distinction.
