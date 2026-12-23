# What a common reservoir can supply

The first three sections use `CNNA.PaperEUnit.Limits`. They concern a single normalized real cell in the existing complex bank. At input the rest of the apparatus is in the same pure state in both experiments. This is a restriction on preparation. A second incoming mode that already distinguishes the experiments changes the problem.

## The preparation test

`Unit16LLoad` defines `Protocol`. For arbitrary finite bank depth, `attach` multiplies one real Ω vector by a normalized array of complex coefficients. The array need not factor across its indices. Any finite succession of common bank unitaries (`Iso`) can follow. Intermediate correlations, back action and depletion are unrestricted. The final signal need not survive. The normalized real pairing is half the real part of `form`, since Ready and a full record have squared norm two.

For any live cell $v$ with initial lamp weight $\ell$, write $x=f(R)$ and $y=f(v)$. The theorems `gram` and `distance` give
$$
K(x,x)=K(y,y)=1,\qquad K(x,y)^2=1-\ell .
$$
By contrast, the matched bank of `Unit15Optimal.overlap` with $m$ added factors has squared overlap $(1-\ell)^{m+1}$. In `Unit16LPrepare`, `separation` proves strict separation for every $m\ge1$ and $0<\ell<1$, even across different bank depths. The theorem `no_products` rules out exact preparation of the two target states. In particular two additional matched factors cannot be obtained this way. The argument does not forbid creating correlations. It quantifies why redistributing distinguishability within the bank cannot provide the extra distinguishability.

## An output criterion independent of the desired final states

A fixed readout splits $K=L+M$ on all pairs, with nonnegative diagonal weights and a Cauchy inequality for each part. This is `Test` in `Unit16LCubic`. Define $\eta=L(x,x)$ and $p=L(y,y)$. These are normalized response weights. Their identification with physical click rates requires additional assumptions. For any live cell `no_extra` gives $\eta=0\Rightarrow p\le\ell$ and `full_dark` gives $p=1\Rightarrow\eta\ge1-\ell$.

Take the actual Ready and first record modes $R,Q$ and $v=rR+tQ$ with $r,t>0$ and $r^2+t^2=1$. The theorem `cube_cell` in `Unit16LPlane` derives the target $c^2$ from the existing unit-gain renewal step. Put
$$
d=r^3,\quad c=\sqrt{1-d^2},\quad a=rc-td,\quad b=tc+rd.
$$
The theorem `cubic_tradeoff` gives an error bound, including approximate readout,
$$
ab(p-c^2)\le cd(\eta-a^2).
$$
All four factors are positive by `Unit16LAngle.lower_data`. In particular a shortfall of at most $\delta$ requires $\eta\ge a^2-ab\delta/(cd)$. The divided form is an algebraic restatement. Lean proves the undivided inequality. To see the key step, use the two Cauchy inequalities to bound $2acL(x,y)$ by $c^2\eta+a^2p$ and $2bdM(x,y)$ by $d^2(1-\eta)+b^2(1-p)$. Multiply by $bd$ and $ac$ respectively, sum, use $K(x,y)=ac+bd$ and cancel $bc-ad=t>0$. The algebra is checked in `Unit16LYoung` and `Unit16LTangent`.

The endpoint $p=c^2$ has sharp minimum $\eta=a^2$ by `leakage` and `sharp`. A projection onto the complex line of $f(aR+bQ)$ realizes both equalities. This is one fixed readout for the tested pair. It may depend on the protocol and the specified pair. It establishes attainability in the readout class, without constructing a localized physical detector or an energy source.

## Numerical check on the H10 cell

`Unit16LActual.prepared` identifies `Control.partialCell` from the existing contact with $r=1/2$ and $t^2=3/4$. The theorem `calibrated` proves necessity and attainability for this state. Simplifying the expressions by hand gives
$$
c^2=63/64,\qquad
a^2=\left(\frac{\sqrt{63}-\sqrt3}{16}\right)^2
=\frac{33-3\sqrt{21}}{128}\simeq0.1504083821.
$$
The decimal and radical simplification are outside Lean. At exact darkness the output is bounded by $3/4$. A full output requires a dark weight of at least $1/4$. Pre-correlated sources, independent later inputs carrying additional information and conditional runs discarded from the statistics are outside this conclusion. No bound on absolute energy gain follows from the dimensionless response test alone.

## Routing a recorded component and testing the restriction

`Unit16LSplit`, `Unit16LVector` and `Unit16LProject` use the separate namespace `CNNA.PaperEUnit.Tag`. Write $Pz=R\langle R,z\rangle/2$ on the real cell and $Q=I-P$. On the two outer sectors the fixed exchange acts by
$$
(x,y)\longmapsto(Px+Qy,\ Qx+Py)
$$
componentwise on both inner sectors and both complex coordinates. The theorem `reversible` gives a complex-linear unitary involution on the full bank. With a blank second sector, `first` and `second` identify the two outputs, including signs, as $Px$ and $Qx$. The readout is designed to follow the contact, on the established span of Ready and already written records. On that span the normalized weight of $Qx$ agrees with the lamp weight. This use requires the span proof for the actual state.

The restriction has an exact negative control. Before release, the existing Armed mode is perpendicular to Ready but dark at the aperture. For a unit input in that mode, `armed_control` proves that the initial lamp weight is zero and the entire input appears in the second sector with unit weight. Thus a projected component cannot be identified with the aperture for general bank inputs. This test neither amplifies a single weight nor presumes a preloaded copy of the input.
