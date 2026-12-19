# Collective rotations in four coordinates

[CollectiveSpectrumDraft.lean](CollectiveSpectrumDraft.lean) checks a finite algebraic part of the two-clock calculation. Every declaration below has the prefix `LocalStar.Rootless.CollectiveSpectrum.` The direct imports are `LocalStar.PolyIdentity` for verified polynomial identities and `TreeAnalysis.OrderedField` for order arguments. The proof uses the native `CRing` and, for inequalities, `TOField` interfaces. No order instance for the completed energy space is presumed.

## What is specified

The ordered basis has two pairs. Its intended Gram matrix has two identity diagonal blocks and cross block $\operatorname{diag}(c,0)$. Write $\rho=c^2$. The Lean input is the coordinate action itself. On a column $(j,k,l,m)$, `first` adds

$$(-a(j+cl)+sk,\ -s(j+cl)-ak)$$

to the first pair. Then `second` adds

$$(-b(l+cj)+tm,\ -t(l+cj)-bm)$$

to the second pair, using the updated $j$. Their composition is `word`, denoted $V$. Both signs of each sine are allowed in the characteristic polynomial. The first reading below uses a specified sign. The cross block and order are assumptions of this model. Establishing them for actual response maps on the full carrier is a separate obligation.

## What is derived

`shifted` evaluates the four images of the coordinate columns and applies an explicit Laplace expansion. With $a^2+s^2=2a$ and $b^2+t^2=2b$, `shift_expansion` and `shift_reduction` give `characteristic` over a commutative ring,

$$\det((1+x)I-V)=x^4+T x^2(1+x)+D(1+x)^2,$$

$$T=2(a+b)-ab\rho,\qquad D=4ab(1-\rho).$$

`trace_formula` derives $\operatorname{tr}(I-V)=T$ even without the two normalization conditions. `determinant_formula` gives $\det(I-V)=D$ under those conditions. `product_arity` proves $pD=4ab$ given $p(1-\rho)=1$. This keeps division out of the ring proof.

`factor_characteristic` checks the factorization into $x^2+u(1+x)$ and $x^2+v(1+x)$ **given** $u+v=T$ and $uv=D$. For a real decomposition into two rotation planes with $u=2(1-\cos\phi_f)$ and $v=2(1-\cos\phi_s)$, the usual sum and product of cosine losses are thus $S=T/2$ and $P_*=D/4=ab/p$. This interpretation requires a real rotation decomposition. The Lean proof does not extract angles or eigenvectors.

`decay` sets $a=8\lambda(1-\lambda)$. Given $r^2=\lambda$ and $h^2=1-\lambda$, `spin_square` and `calibrated` prove the first normalization for $s=4(1-2\lambda)rh$. The same theorem can be applied to $b$ using $\mu$. For $w=(r,h,0,0)$, `firstLoss` is the coordinate expression for $1-\langle w,Vw\rangle$. Theorems `first_loss` and `loss_formula` derive

$$d=a+b\rho\lambda(5-20\lambda+16\lambda^2).$$

This is one reading. Recovering a weight from $d$ requires a further identification of the observed modes.

`disc_decomposition` proves

$$T^2-4D=4(a-b)^2+4ab\rho(4-a-b)+(ab\rho)^2.$$

`calibrated_ceiling` and `decay_bounds` give $0<a,b\le2$ for $0<\lambda,\mu<1$. With $0<\rho<1$ as well, `separation` proves $D>0$ and $T^2-4D>0$. The endpoint exclusions matter. For $\rho=0$ and $a=b$ the discriminant vanishes. For $\rho=1$ the determinant vanishes.

## Verification and remaining scope

The isolated module compiled with `lean -j1` and passed `leanchecker` replay. A separate axiom inspection found no axioms for `product_arity` and only `propext` for the other fourteen public theorems. Polynomial certificates are checked in the kernel by `decide +kernel` and interpreted by `polyCheck_sound`.

The four columns have yet to be identified with the proposed invariant subspace of the native Ω operations. No theorem here establishes the two spectral weights, uniform frequency asymptotics, a preferred repetition rule, a common clock, or an autonomous global dynamics.
