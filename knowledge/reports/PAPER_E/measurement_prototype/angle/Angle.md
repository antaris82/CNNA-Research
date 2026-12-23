# A native normalized angle for the lag formulas

`CosAngle.lean` and `CosUnique.lean` use the namespace `CNNA.PaperEAngle`.
Their sole upstream import is `Phase3_0261.CL288NativeBinaryPhaseCounter`.
The argument is a native `Quad`, a pair in $Q_*^2$ evaluated as
$x=a+b\sqrt7$ in `TreeR QStar`. The output is measured in units of $\pi$.

## Construction

Define $T(x)=2x^2-1$ on pairs by exact arithmetic. Start at $a_0(x)=0$ and use
$$
a_{n+1}(x)=
\begin{cases}
a_n(Tx)/2 & x\ge0, \\
1-a_n(Tx)/2 & x<0 .
\end{cases}
$$
The branch comes from `decideNonneg` on $Q_*(\sqrt7)$. No real comparison
oracle is used. Each branch maps the unit interval into itself and changes
distances by a factor $1/2$. Consequently $|a_m(x)-a_n(x)|\le 2^{-k}$ for
$m,n\ge k$. The native Cauchy name has identity modulus. Its quotient
$A(x)$ satisfies $|A(x)-a_n(x)|\le 2^{-n}$ by `close`.

`positive` and `negative` prove the branch equations for $A$ by direct
equivalence of shifted names. `antitone` follows from finite comparison,
with two order reversals on the negative branch. The construction is
total on pairs. `at_one`, `at_zero`, `at_minus_one`, `range` and
`antitone` imply clamping outside $[-1,1]$. `opposite` gives
$A(-x)=1-A(x)$, including at the branch boundary.

## Uniqueness and the ordinary formula

`inside_T` proves that $T$ preserves $[-1,1]$. On this domain
`Characterization` requires only values in $[0,1]$ and the two branch
equations. `contraction` shows any two such functions differ by at most
$2^{-n}$ for every native $n$. `unique` identifies either one with $A$.
The proof needs neither continuity nor monotonicity of the comparator.
For $x_*=-3/4+\sqrt7/2$, `beta_inside` and `unique_beta` specialize this
result to $\texttt{beta}=A(x_*)$.

In the usual real presentation, $B(x)=\arccos(x)/\pi$ has that range.
For $\theta=\arccos(x)$, $T(x)=\cos(2\theta)$. The principal angle of
$T(x)$ is $2\theta$ on the right half and $2\pi-2\theta$ on the left.
Thus the ordinary formula satisfies the characterizing equations.
This last identification is an external mathematical argument. The Lean
proof specifies the angle on the native scalar carrier by existence and
uniqueness. It imports no Mathlib, trigonometric axiom or field bridge.
A machine-checked comparison with `Real.arccos` would need a separate
order-preserving scalar map, compatibility with limits, and the principal
branch laws on that target.

## Reproduction

In the same native Lean 4.35.0 environment as the lag modules, with the
upstream import built, run the following in the directory of these files.

```bash
set -e
export LEAN_PATH=".:${LEAN_PATH}"
for f in CosAngle CosUnique; do
  lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
leanchecker --verbose CosAngle CosUnique
{
  echo import CosUnique
  sed -n 's/^theorem \([A-Za-z0-9_]*\) .*/#print axioms CNNA.PaperEAngle.\1/p' CosAngle.lean CosUnique.lean
  echo "#print axioms CNNA.PaperEAngle.negative'"
} > AngleAxioms.lean
lean -j1 -DwarningAsError=true AngleAxioms.lean
```

Author checks passed. All 26 public theorem probes used at most
`propext` and `Quot.sound`. Kernel replay succeeded for both modules
against the imported dependencies. Independent review remains pending.

A short rational check of the first 13 decisions gives
$a_{13}(x_*)=1253/4096$ with error at most $1/8192$. The calculation
below is independent of Lean. Exact iteration grows expensive because
$T$ squares its argument at each step.

```python
from fractions import Fraction as Q
a, b = Q(-3,4), Q(1,2)
path = []
for _ in range(13):
    right = (a >= 0 and b >= 0 or a >= 0 > b and a*a >= 7*b*b
             or b >= 0 > a and 7*b*b >= a*a)
    path.append(right)
    a, b = 2*(a*a + 7*b*b)-1, 4*a*b
value = Q(0)
for right in reversed(path):
    value = value/2 if right else 1-value/2
assert value == Q(1253,4096)
print(value, value-Q(1,8192), value+Q(1,8192))
```
