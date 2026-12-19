# A fixed number of observations under refinement

[StarTailDraft.lean](StarTailDraft.lean) imports `StarBoundDraft` and `ConsolidatedR87.MetricComplexRoot`. New names have the prefix `LocalStar.Rootless.StarTail`. The operators, arities $q<M$, energy $\mathcal E$, gain $\mu$, defect $\delta=\mu(1-\mu)$ and sharp regional error coefficient $L_r$ are those of [the admitted star](BOUND.md). The limit theorems below are native. The interpretation using sine in that preceding note remains analytical.

## The exact link

For every hidden preparation $h$ with $Dh=0$ and every nonnegative integer $r$, `hidden_even` proves

$$
\mathcal E(W^{2r}h-h)=4\mathcal E(DW^r h).
$$

For $R=2D-I$, `reflection_twist` moves the power of $W$ across the pairing by the identity $B(Rx,W^ry)=B(RW^rx,y)$. Taking $x=h$, $y=W^rh$ and using $Rh=-h$ gives $B(W^{2r}h,h)=\mathcal E(h)-2\mathcal E(DW^rh)$. Expanding the squared distance proves the equality. The argument retains the ordered pair of reflections throughout.

## Quantitative estimates

`turn_isometry` and the native `LocalStar.Rootless.r87C_haarDist_triangle` give `even_distance` by telescoping in the actual distance. Squaring once at the end yields `even_bound`. Applying the exact link to the single unit witness of `StarBound.hidden_sharp` gives `leakage_bound` and `leakage_tail`.

$$
\begin{aligned}
\mathcal E(W^{2r}x-x)&\le 16r^2\delta\,\mathcal E(x),\\
L_r&\le 4r^2\delta\le 4r^2/q.
\end{aligned}
$$

The bounds hold for every $r$, including zero. The numbers $4r^2$ and $16r^2$ use the native path count. They provide sufficient budgets and need not be optimal at fixed arity.

For rational $\varepsilon>0$, `cutoff` is the native `TOField.archBound` applied to $a/\varepsilon$. The hypothesis is on the lower **index** $k$, whose arity is $q=k+2$. If $k\ge\mathrm{cutoff}(a,\varepsilon)$, then $a/q<\varepsilon$ by `cutoff_spec`. The same index threshold works for every strictly larger target index.

| Budget $a$ | Native consequence |
|---|---|
| $4r^2$ | `leakage_small` gives $L_r<\varepsilon$. `prediction_small` bounds the squared error of predicting $DW^r x$ by $DW^r Dx$ by $\varepsilon\mathcal E(x-Dx)$. |
| $16r^2$ | `even_small` gives $\mathcal E(W^{2r}x-x)\le\varepsilon\mathcal E(x)$ for every preparation. |

## Quantifiers at the limit

Fix $r$ and the pin. Let the larger index be any function $m(k)>k$. `leakage_limit` proves `TreeR.ConvergesTo` zero for the sharp regional coefficient. `even_limit_unit` gives strong convergence back to the input on the energy unit ball with the explicit threshold above. `even_limit` gives `LocalStar.Rootless.OmegaHaarCompletionConverges` for each vector on the full carrier, using an Archimedean bound for its energy. No monotonicity of $m(k)$ or further choice of representatives is required.

The vanishing prediction error compares two readings at the same $k$. It supplies no identification between the changing observed spaces. Strong convergence here concerns even powers on the common carrier. The threshold grows with $r$, so the fixed-stride limit alone cannot select a physical rate or justify an exchange of the refinement and large-time limits.
