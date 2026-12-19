# Sharp errors for the admitted finite star

[StarBoundDraft.lean](StarBoundDraft.lean) imports `StarResonanceDraft`. Draft names below have prefix `LocalStar.Rootless.StarBound.`. Fix a pin on the full `LocalStar.Rootless.OmegaHaarNamedEnergyCompletion`. Write $D$ for the native base projection, $E$ for `StarCompression.star`, and $W=(2D-I)(2E-I)$ for `StarCompression.turn`. Use $B$ for the native pairing and $\mathcal E(x)=B(x,x)$. The two actual arities $q<M$ are `r248Arity k` and `r248Arity m`.

$$
\mu=\frac{M-q}{q(M-1)},\qquad \delta=\mu(1-\mu),\qquad z=4\mu-2.
$$

## Displacement on the full carrier

`full_bound` and `sharp` give

$$
\mathcal E((W^2-I)x)\le 16\delta\,\mathcal E(x).
$$

Every visible contrast attains equality by `visible_exact`, and `unit_visible` constructs one of energy one. These statements concern all inputs to a fixed finite star. They use no finite-dimensional hypothesis on the carrier.

1. Set $U=DE(I-D)$ and $V=(I-D)ED$. The lemmas `up_pair` and `orthogonal` prove adjointness and orthogonality of their ranges. `StarCompression.crossing_span` puts $Ux$ in the visible contrast span. On this span `StarCompression.compression` gives $DEv=\mu v$. Thus $UVv=\delta v$, and `up_down_up` and `down_up_down` give $UVU=\delta U$ and $VUV=\delta V$.
2. With $A=UV+VU$, `skew_square` and `active_square` give $\mathcal E((U-V)x)=B(x,Ax)$ and $\mathcal E(Ax)=\delta B(x,Ax)$. Positivity of $\mathcal E(Ax-\delta x)$ and $\delta>0$ give the bound in `bessel`.
3. `turn_gap` proves $W-W^{-1}=4(U-V)$. Pair preservation gives $\mathcal E((W^2-I)x)=16B(x,Ax)$ by `displacement_square`. On the visible span `active_visible` gives $Av=\delta v$.

## What a regional prediction misses at every stride

Define $C_0=1$, $C_1=z$, $C_{j+2}=zC_{j+1}-C_j$. Set $w_0=0$ and $w_r=2C_{r-1}(z)$ for $r\ge1$. The Lean implementation uses `VisibleStride.coeffPair` and `StarStride.orbit`. For every $h$ with $Dh=0$,

$$
DW^r h=w_r DEh,\qquad
\mathcal E(DW^r h)\le L_r \mathcal E(h),\qquad L_r=\delta w_r^2.
$$

`hidden_exact` uses `StarResonance.read_recurrence` on the vector readout. Its first two values are zero and $2DEh$ and the crossing lies in the visible span. `hidden_bound` applies the commutator estimate. `hidden_sharp` constructs **one** hidden unit vector attaining equality simultaneously for every stride. This vector is `StarCompression.transfer` of a unit visible contrast. `normalized_crossing` proves its crossing has energy $\delta$.

`prediction_bound` applies this to $h=x-Dx$. A predictor given only $Dx$ can evolve that projection for $r$ steps before reading it again. Its error obeys

$$
\mathcal E(DW^r x-DW^r Dx)\le L_r\,\mathcal E(x-Dx).
$$

For two turns $L_2=16(1-2\mu)^2\delta$. This differs from the full displacement coefficient $16\delta$. The prediction uses one initialization followed by the full word. Repeated projection after each step describes another protocol.

## Analytical consequences

These deductions are outside the Lean statements. For fixed $r$, `delta_lt` gives $\delta<1/q$ uniformly over $M>q$. Consequently both error coefficients vanish as $q$ grows. This argument leaves growing strides unrestricted. In ordinary real analysis put $\theta=2\arcsin\sqrt{\mu}$. Then $z=-2\cos\theta$ and $L_r=\sin^2(r\theta)$ by the sine recurrence. Strides with $r\theta\to\pi/2$ retain a full unit of hidden signal. For $M=q+1$, $\mu=1/q^2$ and $r/q\to\pi/4$ suffices. This is a sampling result for the specified word. It does not derive a physical clock.

The sharp regional coefficient also gives a minimax statement for hidden energy at most one. For the two opposite hidden unit witnesses, the observed input is zero and the outputs are $a,-a$ with $\mathcal E(a)=L_r$. Any predictor of this input returns the same $b$ for both. Its two squared errors average to $L_r+\mathcal E(b)$, so neither a nonlinear rule nor a constant offset can improve the uniform worst-case bound. Extra observations or restrictions on preparations change that problem.
