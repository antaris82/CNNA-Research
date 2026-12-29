# Paper A · English insertions for review

## §6.4 · After the displayed rotation

This is the port rotation H2 of Paper E R2, equation (2.2). The rule H6 that converts cumulative doses to marks is a separate assumption.

## §7.4 · Between the real readout and the two-preparation box

```tex
\textbf{Recovering the angle from contrast alone.}
Use the two preparations of Theorem 8 and the same calibrated taps with
\(\det(u,v)\ne0\). Put \(z=(\Delta I(u,v)/\det(u,v))^2\).
Theorem 6 gives \(0<\lambda_k<1/(q+1)\le1/3\), since \(r-q<r-1\).
Thus the smaller root is forced,
\[
 z=4\lambda_k(1-\lambda_k),\qquad
 \lambda_k=\frac{1-\sqrt{1-z}}{2}.
\]
For two admissible readings the difference factors as
\(z-z'=4(1-\lambda_k-\lambda'_k)(\lambda_k-\lambda'_k)\).
Hence \(\lvert\lambda_k-\lambda'_k\rvert\le(3/4)\lvert z-z'\rvert\).
This estimate concerns normalized squared contrasts. Nearly parallel taps
can amplify raw measurement errors. With the same two widths and the two
admissible lengths of \S6.5 the recovered values determine both widths.
Squaring discards the orientation. This inverse and its estimate are
analytical consequences of Theorems 6 and 8.
```

## §8.1 · Before the next subsection

```tex
\textbf{A compatibility test from the register.}
For the binary protected register on the full real energy completion, a
real-linear \(J\) satisfying \(J^2=-I\) cannot commute with both the
protected round and the re-minimization for a chosen register cut.
The pair would preserve a three-dimensional transfer space under \(J\).
The obstruction concerns these simultaneous requirements. It leaves the
marked rotation plane and a complex structure for a separate evolution
untouched.
\href{https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/NoComplex.lean\#L91}{Register compatibility (CL-301)}
```
