# A channel pair attaining the dark-control bound

These four modules extend `Unit15Optimal`. They are independent of the three-input detector test. The ambient complex space is the existing finite bank at depth \(n\). It carries the Hermitian form \(F_n\) from `Unit15Network.form`, conjugate-linear in its first argument. Put \(k(x,y)=\frac12\operatorname{Re}F_n(x,y)\). Ready and the admissible product inputs have unit norm under this normalization.

## One fixed pair of channels

For any \(d\) with \(k(d,d)=1\), use the full complex dark line and its orthogonal complement,

\[
 P_dx=\tfrac12 F_n(d,x)d,\qquad T_dx=x-P_dx,
 \qquad
 L(x,y)=k(T_dx,T_dy),\quad R(x,y)=k(P_dx,P_dy).
\]

In `Unit15DAttainLine`, these four operations are `onto`, `residual`, `accepted` and `rejected`. The real and imaginary parts of the coefficient both enter the existing complex scalar action. The theorem `compressed` gives \(F_n(d,P_dx)=F_n(d,x)\). The theorem `orthogonal` gives \(k(P_dx,T_dy)=0\) for arbitrary bank vectors.

Theorem `realize` proves all three obligations of `Channels` on **the entire bank**. In particular both Cauchy inequalities hold for every pair of inputs. Their proof uses the inherited nonnegative real pairing on the bank, testing linear combinations without division. If \(k(x,y)^2>k(x,x)k(y,y)\), testing \(-k(x,y)x+k(x,x)y\) forces \(k(x,x)=0\). Interchanging the vectors forces \(k(y,y)=0\), and testing \(-k(x,y)x+y\) then contradicts positivity. This argument handles null vectors constructively.

## Attainment on the supplied family

Choose \(d\) to be the specified `dark` input. Let \(y=\texttt{supply}(v,a,b,n,1)\) with \(v\) live and \(a^2+b^2=1\) real. The proof of `supply_real` shows that the imaginary part of \(F_n(d,y)\) vanishes. Thus

\[
 R(y,y)=k(d,y)^2=(a^2)^n(1-\mathrm{lamp}(v)),\qquad
 L(y,y)=1-R(y,y)=\texttt{outcome}(v,a,b,n).
\]

The last two equalities use `overlap` and `actual_yield`. The accepted response is zero on \(d\). The same pair for a fixed \(d\) works simultaneously for the full supplied family. The equality with the measured output is proved on that family only. A proof that the original meter equals this projection on arbitrary bank states would require a separate argument.

The statement `Attains` is proved before the scan by `before_scan` and after the scan by `after_scan`. In the latter case the reference vector is the transported dark input. The more general `attain` requires only preservation of the Hermitian form. These statements concern a deterministic quadratic response. They do not identify an individual click or derive the bank preparation.

Compile after `Unit15Optimal` in the order `Unit15DAttainForm`, `Unit15DAttainCS`, `Unit15DAttainLine`, `Unit15DAttain`. The namespace is `CNNA.PaperEUnit.Detector`.
