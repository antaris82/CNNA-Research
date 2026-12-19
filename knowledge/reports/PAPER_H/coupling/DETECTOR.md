# Can the two preview bits be read in one preparation?

[Actual tests](MUTUAL.md) · [Affine obstruction](AFFINE.md) · [Finite Gram checks](mutual.py)

This section adds a conventional pure-state and detector comparison to the exact Gram realization. It assumes one copy, an initially fixed apparatus, linear isometric coupling and orthogonal record channels, with squared norms interpreted as probabilities. Neither that interpretation nor the experimental access is inferred from Ω. The control script checks the vectors in the earlier [finite realization](../reactivation/controls/reactivation.py). The detection bound is an analytical result, separate from the native proofs.

## Four distinguishable descriptions, four nonorthogonal signals

The vectors $z,R,Q$ of the realization are orthogonal with squared norms $1,1/2,1/4$. In their normalized axes write
$$
p_{ab}=\frac{(1,s_a/\sqrt2,s_b/2)}{\sqrt{7/4}},\qquad s_j=2j-1 .
$$
The absolute overlaps for a change of only the first bit, only the second bit and both bits are $3/7,5/7,1/7$. Perfect orthogonal records distinguishing any two would violate preservation of their nonzero overlap. Moreover $p_{00}+p_{11}=p_{10}+p_{01}$. A record component vanishing on three preparations must vanish on the fourth by linearity. Even allowing inconclusive results cannot yield an error-free positive identification of **any one** of the four from a single copy.

An output state required to remain pure up to phase with an arbitrary accompanying apparatus state must have the form $p'_i\otimes h_i$ with $\|h_i\|=1$. Isometry then requires $|\langle p_i,p_j\rangle|\le|\langle p'_i,p'_j\rangle|$. For both the simultaneous and the upper-first updates, $00,01$ go from $5/7$ to $1/7$. For the reverse sweep $00,10$ go from $3/7$ to $1/7$. The drops persist for all polarities. Thus this fixed-apparatus implementation fails even up to phase. Initial correlations, conditional success, multiple copies or only partial output data would be different tests.

## Sharp one-copy success rate

For any orthogonal record readout following a common isometry, denote the branch maps by $K_i$ for the four guesses $i$. They satisfy $\sum_i\|K_i e_j\|^2\le1$ for each of the three unit axes $e_j$. Write $d=(1,1/\sqrt2,1/2)/\sqrt{7/4}$. The triangle inequality, first on the output space and then on the four-index Euclidean space, gives
$$
\sqrt{\sum_i\|K_i p_i\|^2}
\le\sqrt{\sum_i\big(\sum_j d_j\|K_i e_j\|\big)^2}
\le\sum_j d_j.
$$
The least success probability is bounded by the uniform mean. Both attain the same upper bound. Embed the three axes isometrically as the columns with entries $1/2,s_a/2,s_b/2$ indexed by $(a,b)$. They are orthonormal. Read the four coordinates. Every correct output has amplitude $(\sum_j d_j)/2$. Therefore
$$
\sup_K \min_i \Pr(\text{correct pair}\mid i)
=\frac{(1+1/\sqrt2+1/2)^2}{7}
=\frac{11+6\sqrt2}{28}.
$$
No uniform prior is needed for this worst-case statement. The construction is a special case of the square-root measurement for geometrically uniform sets studied by [Eldar and Forney](https://arxiv.org/abs/quant-ph/0005132). The bound here follows directly from the displayed inequalities. This is an upper bound even if a real regional detector has fewer operations available.

The formal predicates distinguish the *descriptions* exactly. Reading the same two bits from an unknown single signal is a separate physical obligation. This obstruction does not rule out dynamics operating on internal state variables without a detector. Nor does an optimized record probability specify why one outcome occurs.
