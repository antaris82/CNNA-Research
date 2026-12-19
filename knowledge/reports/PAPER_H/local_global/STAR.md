# A finite star on the completed Ω energy space

[StarCompressionDraft.lean](StarCompressionDraft.lean) works in the namespace `LocalStar.Rootless.StarCompression`. All declaration names below use this prefix unless otherwise indicated. The two direct imports are `Phase3_0212.SiblingDarkGram` and `Phase3_0212.C103Frame`.

## Test of autonomous regional evolution

The choice of two views and the order of the reflections are experimental inputs. Fix a node $v$ and arities $2\le q<m$. Use the actual sector projection $D=P_{v,q}$ on `LocalStar.Rootless.OmegaHaarNamedEnergyCompletion`, child projections $F_i=P_{v\cdot i,m}$ and the finite sum $E=\sum_{i<q}F_i$. Write $R_A=2A-I$ and $U=(R_D R_E)^2$. The Lean parameter `p` is the node. Parameters `k,m` are arity indices, so the two actual arities in the formulas are `r248Arity k` and `r248Arity m`.

**Main result.** `no_closed_square` rules out every function $L$ on the completed space satisfying $DUx=L(Dx)$ for all $x$. Even a nonlinear update cannot recover this reading from the current $D$-reading alone.

Take any nonzero vector $z$ in the span $W$ of the visible R249 contrasts. Put

$$
\mu=\frac{m-q}{q(m-1)},\qquad d=\mu z-Ez.
$$

The pair of inputs $0,d$ has identical reading $D0=Dd=0$. Theorems `squared_read`, `twice_lt_one` and `detail_nonzero` establish the separation

$$
\langle z,Ud\rangle=4(1-2\mu)\langle d,d\rangle\ne0,
\qquad \langle z,U0\rangle=0 .
$$

Since $Dz=z$, these readings detect the difference after projection. The proof in `no_closed_square` builds an actual nonzero contrast with `witness`. The finite child projection itself also fails the test by `exchange` and `no_closed_star`, since $\langle z,Ed\rangle=-\langle d,d\rangle$.

The result concerns this specified global word and this observation map. It allows evolution on a larger visible space carrying the missing information, a preparation-dependent compression, or a different global dynamics. It cannot eliminate all common global clocks. In particular, the word already acts on the completed carrier. What fails is its descent through this one projection for unrestricted inputs.

## Derivation from native modes

- `one_column` adapts the adjacent calculation in `Phase3_0202.FoilMultiChannelSpectrum` to arbitrary arity gaps using `LocalStar.Rootless.r249_ancestor_action`. For $g_{ij}=\langle w_i,w_j\rangle$ the diagonal coefficient is one and the off-diagonal coefficient is $-1/(q-1)$. The code uses `r249Amplitude` for these coefficients. It proves $DF_iw_j=\lambda' g_{ij} w_i$ with $\lambda'=$ `r248CEnergy k m`. Theorem `single_rank` proves $F_iw_j=g_{ij}F_iw_i$ by definiteness of the energy pairing.
- `full_column` uses `LocalStar.Rootless.c103_full_collective_zero`, `LocalStar.Rootless.c103_chart_translate` and `gain_eq` to sum the entire admitted star. `visible_fixed` and `compression` prove $Dz=z$ and $DEz=\mu z$ for every $z\in W$. The coefficient functions in `visible` take values in `TreeR QStar`. They need no zero-sum hypothesis.
- `star_pair` and `star_idem` prove self-adjointness and idempotence. The proof adapts the list argument in `Phase3_0212.CL95ActualSiblingList`. `outer_zero` uses the word argument of `Phase3_0151.SideChildHidden` to prove $DF_c=F_cD=0$ separately for each $c\ge q$. `extras_zero` and `extended_compression` give the corresponding finite-list statement. These facts keep the ambient children outside the view. They do not construct the countably infinite operator sum or compare the full squared words after adding extra children.
- `detail_zero`, `detail_pair` and `gain_bound` prove $Dd=0$, $\langle d(z),d(y)\rangle=\mu(1-\mu)\langle z,y\rangle$ and $0<\mu<1/q$ under strict refinement. The normalization follows from `LocalStar.Rootless.r84C_sqrtR_square` as in `Phase3_0199.GenesisFoilAdjacentTransport`. `transfer_congr`, `transfer_zero` and `transfer_isometry` yield a representation-independent isometry $Tz=d(z)/\sqrt{\mu(1-\mu)}$ into $\ker D$. The direction is specific to the chosen sign of $d$. Theorems `star_detail` and `star_transfer` give its further child response.

The compression and unnormalized identities allow equality of the two arities. Normalization and the obstruction require strict refinement. All sums here are finite. Neither time sampling, a continuum trajectory, a physical energy sign nor measurement outcomes are inferred.

## Local verification

The isolated module compiled with Lean using one thread and passed module replay with `leanchecker --verbose StarCompressionDraft`. A separate axiom inspection of all 37 public theorems returned only `Quot.sound` and, for 33 of them, `propext`. The scalar certificate in `squared_read` uses `decide +kernel` and `polyCheck_sound`.
