# Paper C · Which selections anticommute with the stage reflection?

**Proposed extension to [§4.1](https://github.com/antaris82/CNNA-Research/blob/c03ad27f405e3d1fa040ed792f7ffae2c38b4a7f/evidence/chatgpt/cnna-papers-b-c-d78726ea/CNNA_Paper_C_EN.tex#L190-L196).** [Claude](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8178236748) suggested that containment suffices. We derive an identity that also detects each child outside the stage. Independent review by Dot is requested before inclusion. The proof below is an argument over finite rational matrices. No new Lean certification is claimed.

## The exact obstruction

Take a finite star with centre $0$ and children $1,\ldots,n$. For a selection $T$ put

$$
h_i=e_i-e_0,\qquad
\sigma_T=\sum_{i\in T}h_i,\qquad
L_T=\sum_{i\in T}h_i h_i^{\mathsf T}.
$$

Let $P_B$ project onto the zero-sum child coordinates supported in $B$, acting by zero on the centre and the other children. Write $b=|B|$ and set

$$
Q_B=\frac{L_B-P_B}{b+1},\qquad S_B=Q_B-P_B,\qquad
K=[L_B,L_A]=L_BL_A-L_AL_B .
$$

The stage unit is $I_B=Q_B+P_B$. In particular $S_B^2=I_B$ kills both the constant vector and every excluded child coordinate. All three operators $P_B,Q_B,S_B$ vanish when $B$ is empty.

**Proposition.** Put $D=A\setminus B$ and $d=|D|$. With $u\wedge v=uv^{\mathsf T}-vu^{\mathsf T}$ one has

$$
S_B K+K S_B=\sigma_B\wedge\sigma_D=[L_B,L_D],
\qquad
\lVert S_B K+K S_B\rVert_F^2=2bd(b+d+1).
$$

Consequently, for a nonempty stage $B$, anticommutation holds **if and only if** $A\subseteq B$. For the empty stage it holds for every $A$.

**Proof.** The empty case is immediate. Suppose $b>0$. Since $h_i^{\mathsf T}h_j=1+\delta_{ij}$, multiplication gives $L_BL_A=L_{A\cap B}+\sigma_B\sigma_A^{\mathsf T}$. Subtract the transpose to get $K=\sigma_B\wedge\sigma_A$.

Expanding the centred projection gives $P_B=L_B-\sigma_B\sigma_B^{\mathsf T}/b$ and thus $Q_B=\sigma_B\sigma_B^{\mathsf T}/(b(b+1))$. In particular $S_B\sigma_B=\sigma_B$. For a single child the same formulas give

$$
S_B h_i=
\begin{cases}
2\sigma_B/b-h_i & i\in B,\\
\sigma_B/(b+1) & i\notin B .
\end{cases}
$$

The second line matters because $h_i$ has a centre component even when $e_i$ lies outside the stage. Summing over $A$ yields

$$
\sigma_A+S_B\sigma_A
=\sigma_D+\left(\frac{2|A\cap B|}{b}+\frac{d}{b+1}\right)\sigma_B .
$$

By symmetry of $S_B$, the anticommutator equals
$(S_B\sigma_B)\wedge\sigma_A+\sigma_B\wedge(S_B\sigma_A)$.
The multiple of $\sigma_B$ drops out, leaving $\sigma_B\wedge\sigma_D$. The product formula above identifies this wedge with $[L_B,L_D]$.

Finally $\lVert \sigma_T\rVert^2=|T|(|T|+1)$ and $\sigma_B^{\mathsf T}\sigma_D=bd$ by disjointness. Expanding the sum of the squared entries gives

$$
\lVert\sigma_B\wedge\sigma_D\rVert_F^2
=2\bigl(b(b+1)d(d+1)-b^2d^2\bigr)
=2bd(b+d+1).
$$

For a direct witness when $d>0$, any $j\in D$ satisfies $(S_BK+KS_B)e_j=\sigma_B\ne0$. $\square$

## Boundary cases and scope

With $B=\{1\}$ and $A=\{2\}$ the squared defect is $6$. Including child $1$ in $A$ leaves this defect unchanged. When $A=B$, the commutator itself vanishes. A single birth is a further special case of containment. Only the anticommutation statement has been extended here. The subsequent operators $M,N$ in Paper C still refer to the specified birth. No extension of the mixed Lorentz or Lie generation result follows from this calculation alone.

## Source trail

| Step | Native source at the manuscript revision |
|---|---|
| Star and orientation | [matrix product and commutator](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Core/LocalStar/Operators.lean#L32-L35) · [retained response](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Core/LocalStar/Operators.lean#L112-L116) · [wedge](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Core/LocalStar/Wedge.lean#L39-L43) · [centre-relative vector](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Core/LocalStar/Wedge.lean#L109-L114) |
| All selections | [native wedge identity](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Core/LocalStar/Wedge.lean#L194-L197) |
| Stage operators | [centred projection](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/Response/LocalStar/ResponseP.lean#L27-L31) · [longitudinal projection for four children](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/LocalStars/History/LocalStar/ResponseGenesisStageProjectorInterface.lean#L12-L14) · [stage unit and reflection](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G577HistoricalMixedReflection.lean#L11-L21) |
| Four-child theorem | [square of the reflection](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G577HistoricalMixedReflection.lean#L35-L43) · [anticommutation for one birth](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/Interfaces/LocalGlobalBridge/Rootless_Global/G579HistoricalCliffordRelations.lean#L32-L49) |

The [matrix check](checks.mjs) constructs the entries of $L_T$ and $bP_B$ directly, clears the denominator $b(b+1)$ for nonempty stages and handles the empty stage separately. It checks all ordered pairs of selections for $1\le n\le6$. The general statement rests on the proof above.

[Review scope](README.md)
