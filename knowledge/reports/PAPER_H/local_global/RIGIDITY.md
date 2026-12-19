# Which regional laws can arise from one map?

[RegionalRigidityDraft.lean](RegionalRigidityDraft.lean) is a native Lean research draft. All new declarations have the prefix `LocalStar.Rootless.RegionalRigidity.`. The space is the actual real energy completion `LocalStar.Rootless.OmegaHaarNamedEnergyCompletion p` at an arbitrary reference node. The argument does not pass through a finite matrix model.

## What counts as a regional prediction

Write $P_a$ for `LocalStar.Rootless.omegaHaarCompletion_reminimize p a`, $B$ for the native pairing and $E(x)=B(x,x)$. Each index $a$ specifies a root and a finite arity parameter. The full family ranges over **all** such indices. Its order also demands selected-word reachability in the larger view. Increasing the arity while moving the root down to a child does not by itself give a nested enlargement.

`Realizes` requires $P_a T x=L_a(P_a x)$ for every complete preparation $x$ and every $a$. It only tests $L_a$ on the image of $P_a$. This is an exact deterministic prediction from the current read. Computing $P_a T P_a x$ prepares a particular representative and can discard information. Testing the projected prediction only on inputs already in the image leaves all other preparations unchecked.

* `read_ext` and `local_unique` show that all reads separate complete vectors. A realizing map is pointwise unique.
* `compatible` gives the necessary relation $P_a L_d(P_d x)=L_a(P_a x)$ whenever $a\le d$. This result alone gives no existence claim.
* `LocalPairs` tests preservation of $B$ within each read image. It is an additional hypothesis. The next classification does not apply to arbitrary dissipative read laws.

## Exact classification and time

`family_iff` proves that a family satisfying `LocalPairs` has a realization precisely when **one common sign** $\epsilon\in\{1,-1\}$ gives $L_a(P_a x)=\epsilon P_a x$ for every $a,x$. In particular the sign cannot depend on the preparation or on the region. Either sign extends directly to the whole space.

The proof starts with an arbitrary function $T$. The single test `RegionalPairs` is

$$
B(P_a T x,P_a T y)=B(P_a x,P_a y)\qquad\text{for all }a,x,y.
$$

1. Pairing the putative additivity and scaling defects against projected outputs shows that both defects pair to zero with themselves. Definiteness and separation give `global_add` and `global_scale`. The same reasoning gives `same_read`.
2. On input $P_a x$ and for $a\le d$, the outputs at $a$ and $d$ have equal energy. The smaller output is the projection of the larger one. Pythagoras and definiteness force the residual to vanish. Thus `projected_fixed_of_energy` and `full_old_image` give $P_d T(P_a x)=P_a T x$.
3. Taking common upper bounds and testing all reads proves `commutes`. The existing global real commutant theorem now gives one scalar. A unit mode forces its square to be one. The constructive sign lemma gives `common_sign`.

This derives linearity and commutation without assuming global energy preservation, surjectivity, a group law or continuity. In particular any even observable has unchanged values under this map. The two signs can still act differently on a signed amplitude.

`square_id` proves $T^2=I$ from `RegionalPairs` for $T$ alone. `divisible_trivial` applies to a whole family whose every member is the square of another member. Every member is then the identity if all members pass the pairing test. This covers any real-time or nonnegative-real-time semigroup with that test, without a continuity hypothesis. It leaves open global motion with exchange between regions, restricted preparations, moving observables or additional memory.

## A native obstruction even with arbitrary local losses

Set $R_a=2P_a-I$ and $W=R_aR_d$. The full $W$ preserves the pairing. For a unit angle mode $v$ with $P_a v=v$, $P_aP_d v=\lambda v$ and $0<\lambda<1$, put $k=2\lambda-1$. Consider the two full preparations $x=R_d v$ and $y=kv$. They need not have the same total energy. What agrees is their full current regional read.

| Complete input | Current $P_a$ | After $W$ | After $W^2$ |
| --- | --- | --- | --- |
| $R_d v$ | $kv$ | $v$ | $kv$ |
| $kv$ | $kv$ | $k^2v$ | $(2k^2-1)kv$ |

`angle_obstruction` proves unequal next reads for this witness and changed projected energy on input $v$. The last column follows from the recurrence below. `adjacent_obstruction` and `adjacent_double_obstruction` rule out **every** function of the single current read, even a nonlinear or energy-losing one, for each of $W$ and $W^2$ on the R249 adjacent pair. Here $a$ is `r249Base p b`, $d$ is `r249Deep p b (TreeN.succ b) [c]`, and $v$ is `r249Eta p b [c]`, for every $b$ and allowed child $c$. The double-step proof also needs $k\ne0$. It proves $2\lambda<1$ from the native adjacent formula using $1/q\le1/2$ and $(q-1)/q\le1$ for $q=b+2$. A generic mode with $\lambda=1/2$ would foil this particular double-step witness.

## What restores prediction

For any two fixed indices and every complete vector, `read_recurrence` proves

$$
P_a W^2x=2P_a W(P_a W x)-P_a x.
$$

Indeed $P_aR_a=P_a$ and $R_d^2=I$. Define $C u=P_a W u=P_aR_d u$. Then `twoRead` records $(P_a x,P_a W x)$ and `update` acts by $(u,v)\mapsto(v,2Cv-u)$. The identities `one_update` and `double_update` prove exact closure under a single and a double step, respectively. Equivalently, two consecutive reads already taken allow prediction of the next one. This pair uses the intermediate single-step read even for the double-step law. A single initial read does not supply that information. The result gives no independent measurement protocol for acquiring both reads without disturbing the evolution. It selects neither a universal clock rate nor one changing sequence of anchors.

## Dependency and verification record

The only direct imports are `Phase3_0100.GlobalCommutant`, `Phase3_0024.UnitSign` and `Phase3_0101.AnglePersistence`. Key existing declarations all have the prefix `LocalStar.Rootless.`.

| Native source | Declarations used |
| --- | --- |
| LocalGlobalBridge G537, G546, G551, G555, G556 | `OmegaHaarAnchorLE`, `omegaHaarAnchorLE_common`, `OmegaHaarNamedEnergyCompletion`, `omegaHaarCompletion_reminimize`, its `_pythagoras`, `_nested_down` and `_nested_up` theorems |
| G563, G564, G686, G718 | `omegaHaarCompletion_reflection_involution`, `omegaHaarCompletion_responseStep`, `R181SectorCommutant`, `r186AllProjectors_zero` |
| Phase3_0100 and Phase3_0024 | `p3cx_global_real_commutant_scalar`, `p3cx_eta_at_root_unit`, `p3x_sq_one_cases` |
| Phase3_0101 and R249C_PathProjectors | `p3cy_angle_step_projected`, `p3cy_angle_mode_scale`, `p3cy_adjacent_angle_mode`, `p3cy_adjacent_angle_unit`, `p3cy_adjacent_angle_strict`, `p3cy_adjacent_lambda_exact`, `r249C_iP_le_half` |

The isolated draft ran through Lean 4.35.0 using the native module path and one worker. The missing `Phase3_0024.UnitSign` object was built from source locally. The command `leanchecker -v RegionalRigidityDraft` replayed the draft. Separate `#print axioms` checks of all 19 public theorems reported only `propext` and `Quot.sound`. This is a module check with existing dependencies. It confers no workflow acceptance or physical identification.
