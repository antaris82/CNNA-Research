# Two resonant stars disagree on a shared response

[JoinedStarDraft.lean](JoinedStarDraft.lean) imports [StarSamplingDraft.lean](../local_global/StarSamplingDraft.lean). Draft identifiers below have the prefix `LocalStar.Rootless.JoinedStar.` The construction uses the actual sector projections on `OmegaHaarNamedEnergyCompletion u` for every Ω node $u$.

## Which space is shared?

Choose either child label $i<2$ and let $v=u\cdot i$. Write $P_{a,q}$ for sector reminimization rooted at $a$ with arity $q$. The Lean arity index is $q-2$. The two experiments use

$$
D_0=P_{u,2},\qquad E_0=\sum_{j<2}P_{u\cdot j,3},\qquad
D_1=P_{v,3},\qquad E_1=\sum_{j<3}P_{v\cdot j,9}.
$$

The second star and its turn are transported from $v$ to the same pin $u$ by the native rebase and its inverse. Each turn applies the child reflection first,
$W_a=(2D_a-I)(2E_a-I)$, and $T_a=W_a^3$. For the two arity pairs $(2,3)$ and $(3,9)$ the collective gain is $1/4$. Theorems `first_resonance` and `second_resonance` use `StarResonance.factor` and the two exact gain calculations `StarSampling.binary_triple` and `StarSampling.ternary_nine`. Thus

$$
D_aT_a x=D_aT_a(D_ax)\qquad(a=0,1)
$$

for every input. Separately, `shared_cut`, `shared_read` and `shared_fixed` identify $D_1$ as one summand of $E_0$ and establish $D_1E_0=D_1=E_0D_1$. This inclusion is the one used below. It would be incorrect to substitute $D_0$ for $E_0$.

## An actual pair of modes

At $v\cdot 2$ and $v\cdot 0$ take the binary root evaluation modes `r249Eval` with selected label $i$ and transport both to $u$. Call them $y$ and $z$, respectively. Both have norm one. The omitted label $2$ excludes the first tip from every selected binary path rooted at $u$. The proof of `omitted` uses injectivity of descending words and the absence of a forward cycle. This makes its binary sector edge-disjoint from $D_0$. At the second tip all path labels are admitted. Sector inclusion, rebase covariance, and `StarCompression.present` then give the following equalities.

| Input | $D_0$ | $E_0$ | $D_1$ | $E_1$ | $W_0$ | $W_1$ | $T_0$ | $T_1$ |
|---|---|---|---|---|---|---|---|---|
| $y$ | $0$ | $y$ | $y$ | $y$ | $-y$ | $y$ | $-y$ | $y$ |
| $z$ | $z$ | $z$ | $z$ | $z$ | $z$ | $z$ | $z$ | $z$ |

The projection results are `d0_y`, `d0_z`, `e0_mode`, `d1_mode` and `e1_mode`. Orthogonality follows from self-adjointness of $D_0$ in `y_z_orthogonal`. The two signs follow already at one turn by `y_flips`, `z_stays` and `second_stays`. The three-turn interval matters because both individual parent observations close there.

## An observable distinction and its scope

For the unnormalized test vector $x=y+z$, `probe_first` and `probe_second` yield $T_0x=-y+z$ and $T_1x=y+z$. Both outputs belong to the shared sector. Theorem `phase_test` computes two real pairings,

$$
\langle x,D_1T_0x\rangle=0,\qquad
\langle x,D_1T_1x\rangle=2.
$$

Thus even the squared magnitudes differ. A single overall sign cannot account for this difference. The numbers are unnormalized response readings.

Theorem `no_joint_record` rules out any output $a$ satisfying **both** $E_0a=E_0T_0x$ and $D_1a=D_1T_1x$. Applying $D_1$ to the first equation would force equality of the two readings. The claim is about assigning the two prescribed records at the same tick. The proof assumes no linearity or continuity of an output rule.

The weaker pair of requirements $D_0a=D_0T_0x$ and $D_1a=D_1T_1x$ is consistent for this very input, with $a=x$ by `parent_readings_agree_here`. The separate [ParentReturnDraft.lean](ParentReturnDraft.lean) generalizes this observation. Its theorem `LocalStar.Rootless.ParentReturn.parent_return`, applied in each native pin and transported by `second_rebase` for the second star, gives $D_aT_a=D_a$ on the whole carrier. The identity map therefore realizes both parent observations for all inputs. See [SHARED.md](SHARED.md) for the action on the other child of $u$.

The 39 theorems compiled with Lean 4.35.0. Separate axiom queries returned subsets of `propext` and `Quot.sound`.
