# When does a view keep time?

**Regional prediction, refinement and moving frames**

CNNA · Paper H · Jan Seeck (editor) · 29 December 2026 · R2.1 · [LaTeX source](CNNA_Paper_H_EN.tex)

**Abstract.** What must a regional observer retain to predict a later read? Two consecutive projections suffice for a fixed pair of reflections. In the adjacent experiment even the total energy added to one projection fails at every positive stride. For the full admitted star we classify the exceptions. There are exactly two resonant arity pairs. Each gives a static parent read every three turns. Neither can be continued indefinitely. We next study two limits with changing observations. In the first we fix the receiver and the full state and assume positive initial bank energy. As the depths tend to infinity, strong convergence under two-sided compression is equivalent to subquadratic depth. We give a sequential proof of necessity. Its constructive counterpart is a research draft. In the other, removing the displacement of a moving chart leaves a controlled response increment. We give the additional hypotheses needed to speak about an oscillator, a spacetime translation group or a classical observable.

**Source key** · N registered native · D research draft · C isolated candidate · M Mathlib comparison. All Lean links use the same [source revision](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37).

## 1 What has to be kept fixed?

Choose a pin $`p`$ on the rootless tree $`\Omega`$ of Paper A. Work in the named real energy completion $`H_p`$. Write $`B`$ for its pairing, $`\mathcal E(x)=B(x,x)`$, and $`P_a`$ for re-minimization at anchor $`a`$. A pin fixes coordinates. When a word acts at another node we transport it back before comparing vectors. A finite list of admitted child labels uses part of a countable family. We neither cap the tree at a terminal generation nor replace the exterior by a new independent initial condition.

For $`a\le d`$ the two re-minimizations compose to $`P_a`$ in either order. The family separates vectors. A state $`x`$ may have more than one name. When forming strong limits constructively we specify the needed names and moduli. Norm notation denotes the square root of the energy whenever we give an ordinary real estimate. The native inequalities can instead use squared distances throughout.

**Three different questions**

Does an operation on complete states exist with the prescribed local reads? Does one of those reads determine its own later values? Does an entire family of operations converge on one specified carrier? We shall see a positive answer to the first, a negative answer to the second for a single read, and distinct answers to the third for different choices of comparison.

### 1.1 Two extension tests

Let $`S_a`$ give proposed output reads. In the native projective problem the test for an operation $`U`$ with $`P_a Ux=S_a(P_ax)`$ is

**(1.1)**

```math
P_a S_d(P_d x)=S_a(P_a x)\qquad(a\le d).
```

Necessity follows by applying $`P_a`$ twice through the finer read. Here we assume a track of output names along a cofinal schedule with a specified Cauchy modulus for each input name. For sufficiency one has to build a vector. The construction uses the supplied control of the compatible bundle along a cofinal family, including a Cauchy presentation. The resulting limit has all the prescribed projections. Separation proves uniqueness. Omitting control of the norms would, for instance, allow successive finite truncations of the all-ones sequence in $`\ell^2`$.

Now prescribe *full* outputs $`y_i`$ on inputs $`x_i`$ covering the realized finite packets, with names for the outputs. A nonexpansive extension exists precisely when

```math
\mathcal E(y_i-y_j)\le\mathcal E(x_i-x_j)\quad\text{for all }i,j.
```

Repeated inputs agree. Approximate a named input by packets. The estimate sends these approximants to a Cauchy sequence and shows independence of the name by interleaving. Every sequentially continuous extension must have those limits. A collection of local estimates within individual regions alone leaves the cross terms untested.

> **Lean H01** · N [`necessary`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L33) · N [`unique`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L38) · N [`existence_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L88) · N [`composition_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0217/CL215ProjectiveDynamics.lean#L150) · N [`regional_extension_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0218/CL216CompletionDynamics.lean#L280) · N [`extend_isometry`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0218/CL216CompletionDynamics.lean#L219) · N [`response_uniform_error`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0218/CL216CompletionDynamics.lean#L326)

Suppose, more restrictively, that the proposed read maps preserve the regional pairings on *every* projected range. The regional rigidity theorem leaves precisely the two common signs on those ranges. The proof transports preservation to the full pairing, obtains linearity and commutation with the projections, and uses the scalar commutant. If each member of this family has a square root within it, all members are the identity. A global isometry can move energy between a region and its exterior. Such an isometry need not preserve these regional pairings.

> **Lean H02** · N [`global_add`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L64) · N [`global_scale`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L77) · N [`commutes`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L108) · N [`common_sign`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L116) · N [`family_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L137) · N [`divisible_trivial`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L333)

## 2 Why two consecutive readings suffice

For two orthogonal projections $`D,E`$ (their ranges need not be orthogonal to each other) write $`R_D=2D-I`$, $`R_E=2E-I`$ and $`W=R_DR_E`$. A turn applies the rightmost reflection first. Given $`x`$, put $`y_j=DW^jx`$.

**Theorem 1 · A closed second order recurrence**

For $`j\ge0`$,

**(2.1)**

```math
y_{j+2}=2DWy_{j+1}-y_j.
```

In the single-child adjacent experiment, for every positive $`r`$ there is no function of $`Dx`$ and $`\mathcal E(x)`$ giving $`\mathcal E(DW^rx)`$ on all inputs with $`Dx\ne0`$.

**Proof.** 
We have $`R_DWR_D=W^{-1}`$. Hence $`W+W^{-1}`$ commutes with $`D`$, and $`D(W+W^{-1})D=2DWD`$. Apply this identity to $`W^{j+1}x`$. For the second assertion take the native adjacent unit mode $`v`$ and form $`x=R_Ev`$, $`x'=R_DR_Ev`$. Both have unit energy, and $`Dx=Dx'\ne0`$. In the active plane these preparations have opposite hidden coordinates. Their future squared reads differ by a nonzero factor times the product of the sine and cosine of the stride angle. The exact stride calculation excludes both zeros by rational denominator descent, also at double stride. The same pair separates *all* positive strides.
∎

> **Lean H03** · N [`read_recurrence`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217RegionalRigidity.lean#L227) · N [`all_positive_strides`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217ExactStride.lean#L162) · N [`equal_energy`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217EqualEnergy.lean#L118) · N [`no_energy_predictor`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0219/CL217EqualEnergy.lean#L150)

Here a full vector read was retained. A time series of its squared norms can lose the sign needed by (2.1). Even the two-vector result requires the same operation at the next turn. With a switch, equivalence must be tested on every permitted future word, as in Paper F, §1. For the overlapping pair the difference must lie in the common invisible space characterized by the alternating test.

> **Lean H04** · N [`recovered`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0229/CL227ReverseRead.lean#L181) · N [`no_update`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0229/CL227ReverseRead.lean#L188) · N [`exact_read_bound`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0230/CL228ContrastReturnBound.lean#L51) · N [`noisy_read_bound`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0230/CL228ContrastReturnBound.lean#L62) · N [`future_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0236/CL234SwitchFutureEquivalence.lean#L32) · N [`orders_equivalent`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0236/CL234SwitchFutureEquivalence.lean#L91)

### 2.1 A separate obstruction for whole histories

For the autonomous two-channel example at a spine pin there are orthogonal unit precursors $`Q_{b,j+1}`$. Their lag-zero memory reads after $`i+1`$ steps are $`\delta_{ab}\delta_{ij}`$ on arm $`a`$. Given a horizon, one can therefore hide equal energies until a later read and then obtain opposite arm labels.

There is a useful constructive refinement. For a Boolean stream prepare the precursor of the first true index seen so far, or zero if none has appeared. An observed hit is equivalent to an exhibited true index. Eternal quiet means all bits are false. Deciding quiet for all streams is equivalent to the weak limited principle of omniscience (WLPO). Converting a refutation of quiet to a hit is equivalent to Markov's principle for these streams. Existence of strong limits for *all* the corresponding preparations is equivalent to LPO, the disjunction of all-false and an exhibited true index. The gap between the zero preparation and a first hit explains why a strong Cauchy bound decides more than a finite register does.

> **Lean H05** · N [`sample_pulse`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0222/CL220RegionalLogic.lean#L47) · N [`equal_energy_divergence`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0222/CL220RegionalLogic.lean#L268) · N [`quiet_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0222/CL220RegionalLogic.lean#L108) · N [`hit_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0222/CL220RegionalLogic.lean#L90) · N [`decide_iff_wlpo`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0222/CL220RegionalLogic.lean#L120) · N [`witness_iff_markov`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0222/CL220RegionalLogic.lean#L125) · N [`strong_iff_lpo`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0222/CL220RegionalLogic.lean#L215)

## 3 Every admitted child changes the answer

Fix a parent with actual arity $`q\ge2`$ and let $`m>q`$. Now let $`E`$ be the sum of the $`q`$ orthogonal projections for all admitted children at arity $`m`$. Let $`D`$ denote the parent projection. Native arity indices are $`q-2`$ and $`m-2`$. In particular the binary parent has index zero. The collective gain and trace parameter are

```math
\mu=\frac{m-q}{q(m-1)},\qquad z=4\mu-2 .
```

This change from a single child to the whole star is essential.

**Theorem 2 · Complete classification of sampling**

For a positive integer $`r`$ the following assertions are equivalent.

**(i)** There exists a map $`L:H_p\to H_p`$ with $`DW^rx=L(Dx)`$ for every $`x`$.

**(ii)** $`4\mu=1`$ and $`3`$ divides $`r`$.

**(iii)** $`(q,m)`$ equals $`(2,3)`$ or $`(3,9)`$ and $`3`$ divides $`r`$.

In either case $`DW^3=D`$ and $`W^6=I`$. Every such $`L`$ agrees with the identity on the parent range.

**Proof.** 
Necessity can be tested on one contrast. In coordinates of squared norm $`\mu s^2+(1-\mu)t^2`$, $`D`$ picks the first coordinate and $`E`$ on the test plane projects onto $`(1,1)`$. The turn there has matrix

```math
T=\begin{pmatrix}2\mu-1&2(1-\mu)\\-2\mu&2\mu-1\end{pmatrix}.
```

It has determinant one and trace $`z`$. In $`T^r`$ the upper right entry is $`2(1-\mu)C_{r-1}(z)`$, with $`C_0=1`$, $`C_1=z`$, $`C_{j+1}=zC_j-C_{j-1}`$. Compare a hidden vector with zero. Equal visible outputs require that entry to vanish, even for nonlinear $`L`$.

Each $`C_j`$ is monic with integer coefficients. A rational root must be an integer. Since $`-2<z<0`$, only $`-1`$ is possible. There the sequence is $`1,-1,0`$ repeated. The equation for the arities is $`(4-q)m=3q`$, giving just the two pairs in (iii).

> **Lean H06** · N [`recurrence`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarStride.lean#L22) · N [`obstruction`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarStride.lean#L90) · N [`all_nonresonant`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarSampling.lean#L55) · N [`three_period`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarSampling.lean#L71) · N [`classification`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarSampling.lean#L170) · N [`arity_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarSampling.lean#L286) · N [`positive_stride_classification`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219AdmittedStarClassification.lean#L37)

For sufficiency one contrast would be inadequate. The full crossing calculation puts $`DE(\ker D)`$ in the active gain subspace. By (2.1) a hidden input has $`y_0=0`$ and $`y_1=2DEx`$. On this subspace $`2DWD`$ acts by $`-1`$, giving $`y_2=-y_1`$ and $`y_3=0`$. On parent inputs the decomposition into the shared, contrast and remaining parent components gives the parent return. Equivalently, the native proof synthesizes the parent from its root and last-letter blocks and proves the return on each. Reversal gives commutation of $`W^3`$ with $`D`$ and then $`W^3=W^{-3}`$. Thus $`W^6=I`$. Iteration proves (i).
∎

> **Lean H07** · N [`active`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarResonance.lean#L83) · N [`hidden_triple`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarResonance.lean#L110) · N [`triple_factor`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0221/CL219StarResonance.lean#L135) · N [`root_synthesis`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221ParentReturn.lean#L19) · N [`last_letter`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221ParentReturn.lean#L54) · N [`block_return`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221ParentReturn.lean#L62) · N [`parent_return`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221ParentReturn.lean#L77) · N [`all_returns`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221ParentReturn.lean#L90) · N [`closed_is_static`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221ParentReturn.lean#L102) · N [`triple_parent`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221StarPeriod.lean#L69) · N [`sixth`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221StarPeriod.lean#L88)

**A return can conceal a motion**

At the ternary parent the normalized sibling directions have off-diagonal pairing $`-1/2`$. So do the three phases of one contrast. A different sibling has pairing $`1/4`$ with the first turned vector. The two intermediate phases have identical parent readings, visible energy $`1/4`$ and opposite hidden parts of energy $`3/4`$. Equal Gram matrices of the two triples do not identify their positions in the ambient space.

> **Lean H08** · N [`sibling_angle`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221SimplexAngle.lean#L42) · N [`temporal_angle`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221SimplexAngle.lean#L73) · N [`other_pairing`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221SimplexAngle.lean#L76) · N [`visible_energy`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221SimplexAngle.lean#L80) · N [`hidden_energy`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221SimplexAngle.lean#L85) · N [`same_read`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221SimplexAngle.lean#L148) · N [`opposite_hidden`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221SimplexAngle.lean#L186) · N [`two_links`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221RefinementChain.lean#L31) · N [`no_chain`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221RefinementChain.lean#L43)

Two consecutive increasing resonances must be $`2\to3\to9`$. There is no third link, even when the nodes and positive strides may change. The obstruction concerns a specific prediction requirement. It says nothing about a compulsory interval between actual detector events.

## 4 When two regions ask for different outputs

At the shared ternary node consider two triples of turns, the first on the $`2\to3`$ star and the second on the $`3\to9`$ star. For orthogonal unit modes $`y,z`$, the prepared probe is $`p_*=z+y`$ of energy two. The demanded outputs on the shared range are $`z-y`$ and $`z+y`$. Testing against the unit contrast $`y`$ gives $`-1`$ and $`+1`$. Testing against the preparation $`p_*`$ gives $`0`$ and $`2`$.

The tolerance here bounds *squared* distances. Project both proposed reads to the shared range. The first projection cannot increase the error. For a common candidate $`z+w`$ the average of the two squared distances is

```math
\tfrac12\bigl(\|w+y\|^2+\|w-y\|^2\bigr)=1+\|w\|^2 .
```

Thus at least one error is at least one, and $`z`$ attains one in both original reads. Normalizing the preparation would halve this tolerance. After $`r`$ repetitions of the first triple and $`t`$ of the second, the minimum is zero for even $`r`$ and one for odd $`r`$, independently of $`t`$.

> **Lean H09** · N [`shared_first`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221JoinedStar.lean#L269) · N [`phase_test`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221JoinedStar.lean#L274) · N [`phase_separation`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221JoinedStar.lean#L290) · N [`no_joint_record`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221JoinedStar.lean#L301) · N [`matching_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0224/CL222SharedTicks.lean#L117) · N [`sharp`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0224/CL222JointReadAccuracy.lean#L113) · N [`tolerance_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0224/CL222JointReadAccuracy.lean#L146) · N [`probe`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0223/CL221JoinedStar.lean#L242) · N [`left_value`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0224/CL222JointReadAccuracy.lean#L29) · N [`right_value`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0224/CL222JointReadAccuracy.lean#L34)

There is a natural price for replacing two demands $`u,v`$ by a single response. For $`a+b=1`$,

**(4.1)**

```math
\mathcal E(au+bv)+ab\mathcal E(u-v)=a\mathcal E(u)+b\mathcal E(v).
```

Expansion proves the identity for real weights. The term $`ab\mathcal E(u-v)`$ is a loss for $`a,b\ge0`$. It is strictly positive if both weights are positive and $`\mathcal E(u-v)>0`$. For distinct $`u,v`$ the output respects interchange with weights held fixed precisely at $`a=b=1/2`$. The loss is then a quarter of the squared discrepancy. An independent retained-vector test requires a stable output and preservation of the pairing with *every* stable test vector. Two such outputs have stable difference orthogonal to itself and hence agree. The joined construction supplies that representative. These two criteria express assumptions on the readout.

> **Lean H10** · N [`budget`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0225/CL223MeanResponse.lean#L42) · N [`strict_loss`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0225/CL223MeanResponse.lean#L84) · N [`swap_iff_half`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0225/CL223MeanResponse.lean#L149) · N [`output_stable`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0225/CL223JoinedMean.lean#L76) · N [`conserved_read`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0225/CL223JoinedMean.lean#L64) · N [`unique`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0225/CL223JoinedMean.lean#L83) · N [`stable_sharp`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0237/CL235ConflictToleranceStability.lean#L51) · N [`exact_budget`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0238/CL236SharedToleranceBudget.lean#L32)

In the comparison with two floating centers joined by one edge, let each have $`l,r\ge1`$ external unit edges, with terminal sums $`s,t`$. Exact one-center minimization replaces values by $`(s+y)/(l+1)`$ and $`(t+x)/(r+1)`$ in turn. A full return multiplies the initial coordinate error by $`1/((l+1)(r+1))\le1/4`$. On the graph of the other minimizer the excess energy is quadratic and contracts by at most $`1/16`$, sharply when $`l=r=1`$. Under the specified unequal starting means, strict decrease at every update forces alternation. Repeating a minimization has zero gain. This dissipative calculation gives no rule forcing the reversible turns to alternate.

> **Lean H11** · N [`gap_is_excess`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0226/CL224JoinedSchurRate.lean#L20) · N [`gain_le_quarter`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0226/CL224JoinedSchurRate.lean#L95) · N [`energy_rate_bound`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0226/CL224JoinedSchurRate.lean#L123) · N [`optimal_uniform_rate`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0226/CL224JoinedSchurRate.lean#L152) · N [`loss_split`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0257/CL238SchurSchedule.lean#L60) · N [`strict_schedule_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0257/CL238SchurSchedule.lean#L110)

Take ordered widths $`b_n\le m_n\le l_n`$ with $`b_n`$ tending to infinity. At node $`v`$ project both three-turn demands to the intermediate sector and subtract the child read from the parent read. For a fixed unit-energy state the discrepancy has an edgewise limit $`d`$. Its precise normalization is

```math
\sup_{S\ {\rm finite}}\ \sum_{e\in S}\bigl(d(e)/2\bigr)^2=1 .
```

Indeed $`d(e)`$ is twice the original edge coordinate. The native statement supplies a limiting field and the least upper bound over lists of distinct edges. It need not supply a modulus for summing an enumeration. Exact read equality at every admitted node and stage forces the state to be zero. Doubling the child triple makes this discrepancy vanish in the edgewise limit. This gives no equality at arbitrary finite widths.

For each finite list there is nevertheless a passive unit edge outside it. The escaping edge sequence converges weakly to zero and has no strongly convergent subsequence. Failure of a global solution can escape any one fixed finite set of tests.

> **Lean H12** · N [`only_zero`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0258/CL239GlobalConflict.lean#L166) · N [`no_unit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0258/CL239GlobalConflict.lean#L170) · N [`unit_total`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0258/CL239GlobalConflict.lean#L222) · N [`doubled_child`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0258/CL239GlobalConflict.lean#L176) · N [`finite`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0259/CL240FiniteEscape.lean#L68) · N [`unit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0259/CL240FiniteEscape.lean#L46) · N [`weak`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0259/CL240FiniteEscape.lean#L105) · N [`no_strong_subsequence`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0259/CL240FiniteEscape.lean#L122) · N [`LimitSamples`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0258/CL239GlobalConflict.lean#L202)

## 5 Order, retained information and elapsed time

A scalar row can return at three turns while a deeper component has changed sign. The adjacent three-six calculation exhibits the residual carried by the deeper test and its cancellation after a second triple. It explains why agreement of the two parent records in Theorem 2 alone would have given too weak a condition for equality of full outputs.

> **Lean H13** · N [`adjacentQuarterExactlyAdmitted`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0260/CL241AdjacentGainClassification.lean#L29) · N [`preparedOrbitThreeSix`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0260/CL241AdjacentThreeSixWitness.lean#L79) · N [`row_returns_deep_differs`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0260/CL241SelectedEdgeReturn.lean#L99)

The order and controller results H14--H16 are research drafts (D). The exchange argument below uses the basic operation of partially commutative words [cartier]. The independence relation here is incomparability of distinct event identifiers.

**Proposition 1 · Independence of the ordering**

Give the events distinct identifiers, a precedence relation and state maps $`A_i`$. Consider all finite valid lists with no repeated identifier. Any two such lists with the same support give identical endpoint maps if and only if $`A_iA_j=A_jA_i`$ on every distinct incomparable pair.

**Proof.** 
Test both orders on a two-element support. Conversely take the event executed last by the first list. Every event following it in the second list is incomparable with it. Move it to the end by swaps and apply induction. In the native word convention the head acts last.
∎

For the grid of actual turns the compatibility test is discharged by the regional commutations. Paper F, §1 shows why the time-ordered record is a stronger observable. Moreover the length of a list supplies no duration for one of its operations.

> **Lean H14** · D [`extensions`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/passages/ScheduleSwapDraft.lean#L74) · D [`exact_test`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/passages/ScheduleSwapDraft.lean#L123) · D [`grid_compatibility`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/passages/ScheduleSwapDraft.lean#L164) · D [`grid_equal`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/passages/ScheduleSwapDraft.lean#L176) · D [`local_read`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/passages/ScheduleSwapDraft.lean#L315)

### 5.1 Two requests and a reversible controller

Use the four prepared bit states of the two overlapping sites. Assume both response predicates agree with the specified signed preview tests after the two polarity choices. Call the first three-turn block upper and the next lower, in order along the branch. Execute one enabled triple and recompute. In the two-operation model a move keeps its own bit and flips the other. From $`11`$, choosing the upper block gives $`10`$ and forces the upper block again. The lower choice gives the mirror pair. Alternating the *questions* need not alternate the *actions*.

> **Lean H15** · D [`upper`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/coupling/FiringDraft.lean#L27) · D [`lower`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/coupling/FiringDraft.lean#L33) · D [`ready`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/coupling/FiringDraft.lean#L39) · D [`forced`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/coupling/FiringDraft.lean#L47) · D [`silent`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/coupling/FiringDraft.lean#L54) · D [`two_actions`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/coupling/FiringDraft.lean#L63) · D [`four_actions`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/coupling/FiringDraft.lean#L82)

With a third site the second block is the middle one. The writer acts at the third site. Restrict to the six signed preparations $`\pm x_{11},\pm x_{10},\pm x_{01}`$ used in the three-site construction. A preview recovers the bits, a reference pairing the sign. Assume a rule that depends only on the bits. Permit the upper or middle triple when requested, and the writer when the bits differ. Require an injective step on these six states with no idle action. The two possibilities for positive input sign are

```math
\begin{array}{c|cc}
 \text{requests}&\text{first orientation}&\text{opposite orientation}\\ \hline
 11&T\to 10&S\to 01\\
 10&W_{\rm write}\to -01&T\to 11\\
 01&S\to 11&W_{\rm write}\to -10
\end{array}
```

Negative inputs reverse the output sign. Two reads with a common output read would collide for one choice of signs. Thus the rule induces a fixed-point-free permutation of three reads. There are exactly two. Each circuit uses the writer once. After three decisions the sign reverses and after six it returns. The new controller, its restricted state set and the prohibition of idling are essential hypotheses. The projection algebra alone does not choose an orientation.

> **Lean H16** · D [`write_pair`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/ThirdWriteDraft.lean#L65) · D [`flips`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/ThirdWriteDraft.lean#L146) · D [`forced`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L38) · D [`sensed`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L88) · D [`advance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L139) · D [`choice`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L159) · D [`cycle`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L194) · D [`implements`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L185) · D [`opposite`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L189) · D [`reference`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L200) · D [`faithful`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/triple/RotorRuleDraft.lean#L213)

## 6 Strong limits on the original energy space

For an outward history, let $`s_k`$ be the stabilized snapshot at stage $`k`$ and $`d_k=\mathcal E(x_0)-\mathcal E(s_k)`$. In the native history class all later states have that snapshot and the same total energy. By orthogonal splitting,

```math
\mathcal E(x_n-x_m)\le 2\mathcal E(x_n-s_k)+2\mathcal E(x_m-s_k)=4d_k
 \qquad(n,m\ge k+1).
```

Thus a vanishing debt with supplied modulus and representatives constructs a strong limit. Conversely a strong limit has the full energy and its projections approximate it, forcing the debts to vanish. Compatibility by itself controls the visible parts only.

> **Lean H17** · N [`nested`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0228/CL226LateHistoryEnergy.lean#L31) · N [`snapshot_gain`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0228/CL226LateHistoryEnergy.lean#L37) · N [`tail_diameter`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0228/CL226LateHistoryEnergy.lean#L60) · N [`exists_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0228/CL226LateHistoryEnergy.lean#L77) · N [`budget_necessary`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0228/CL226LateHistoryEnergy.lean#L85)

There is a different question about powers at a *single* star per stage. Choose its node and its two widths afresh each time, let the smaller width grow, and take any finite power at that stage. If these operators converge strongly on all fixed inputs, their limit $`V`$ is an involution. One explanation uses the child reflection, which conjugates a power to its inverse and acts by minus one on the edges leaving the selected node. Off that row a uniform estimate controls all powers. Testing the limit on edge pairs gives symmetry. The strong limit preserves the pairing, so symmetry gives $`V^2=I`$. A divisible family made entirely of these limits is trivial. Products at multiple sites need a separate argument. For the short words satisfying the native smallness bound, asymptotic agreement is equivalent to agreement of the visit parities on each fixed row.

> **Lean H18** · N [`uniform`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0231/CL229OtherPower.lean#L79) · N [`criterion`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0232/CL230MaskLimit.lean#L149) · N [`involutive`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0232/CL230MaskLimit.lean#L157) · N [`words_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0233/CL231WordParityEquivalence.lean#L57) · N [`same_limits`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0233/CL231WordParityEquivalence.lean#L71) · N [`Realizes`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0235/CL233PowerLimit.lean#L136) · N [`finite_symmetry`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0235/CL233PowerLimit.lean#L91) · N [`involutive`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0235/CL233PowerLimit.lean#L128) · N [`divisible`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0235/CL233PowerLimit.lean#L139)

### 6.1 What can be seen with fixed test vectors?

In the growing-width experiment at a fixed pin, let $`P`$ mask precisely the edges leaving that pin. If the measured cosines converge to $`c`$ with $`c^2\le1`$, the matrix elements of the actions converge to those of

```math
V_c=I-P+cP .
```

The entry calculation for fixed labels and the norm bounds suffice by finite approximation. In particular $`V_0^2=I-P\ne I-2P=V_{-1}`$. A quarter-turn cosine followed by another quarter-turn cosine has lost the second coordinate needed for phase addition. The chord-scaled weak limit has a native formulation with an existential limiting cosine. Promoting it to an evolution group would fail this composition test.

> **Lean H19** · N [`fixed_labels`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedEdgePhaseLimit.lean#L78) · N [`proj`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClock.lean#L25) · N [`visible`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClock.lean#L27) · N [`energy_le`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClock.lean#L78) · N [`entries`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClockLimit.lean#L45) · N [`fixed_carrier_weak_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClockLimit.lean#L86) · N [`no_composition`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedCarrierClockLimit.lean#L94) · N [`chord_scaled_weak_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0263/FixedChordWeak.lean#L135)

## 7 A sharp depth test for a detector

Use the six-arm site of Paper F, §5.1. Two internal coordinates form a bank which carries amplitudes between contacts. Two incoming streams supply one pair per contact, and two output streams store the result. This local calculation requires no identification with the whole apparatus of E. Fix one full state $`X`$, an admissible site and one of the two axes $`d`$. Take the prescribed rotor at width $`P=b+2`$ and let $`N`$ count contacts. The operation transports the projection onto the first $`N`$ newly stored outputs back by the inverse word. Call the resulting operator $`F_{b,N,d}`$. The old store is excluded. It is an orthogonal projection,

```math
B(X,F_{b,N,d}X)=\mathcal E(F_{b,N,d}X)=S_{b,N,d}(X).
```

The two axes give orthogonal outputs. For fixed $`b,d`$ the projections are nested in $`N`$ and the construction provides their strong terminal action $`F_{b,\infty,d}`$. The independent limits below change $`b`$ as well.

> **Lean H20** · N [`self`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornEffect.lean#L186) · N [`idem`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornEffect.lean#L190) · N [`diagonal`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornEffect.lean#L195) · N [`orthogonal`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornEffect.lean#L210) · N [`nested`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornNest.lean#L69) · N [`distance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornNest.lean#L74) · N [`modulus`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornNest.lean#L111) · N [`exists_unique`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornTerminal.lean#L44) · N [`symmetric`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornTerminal.lean#L111) · N [`scores`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornTerminal.lean#L118) · N [`complete`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornTerminal.lean#L182)

Write $`E_0`$ for the initial two-component bank energy and $`B_d`$ for the sum of incoming squared projections on axis $`d`$. Let $`R_L`$ retain the bank and the first $`L`$ incoming pairs. An enclosing geometric cut followed by this read agrees with $`R_L`$ when the site is covered. For a varying site that inclusion must be checked anew. We use $`g_b(k)=1-r_b^k`$ where $`r_b`$ is the one-step energy survival fraction of a quiet bank.

**Theorem 3 · Sampling and compression**

Fix the site, axis and full state $`X`$ throughout, with $`L_b\to\infty`$. In (i) use the input $`R_{L_b}X`$. A preliminary geometric cut is allowed if it eventually contains the home sector of this site, so that the retained input is the same.

**(i)** For $`N_b\to\infty`$ and $`N_b/P^2\to\tau\ge0`$, the score $`S_{b,N_b,d}(R_{L_b}X)`$ tends to

```math
B_d+\tfrac12 E_0(1-e^{-16\tau}).
```

For the long window $`N_b=b+P^3`$ its limit is $`B_d+E_0/2`$.

**(ii)** The vectors $`Y_b=R_{L_b}F_{b,\infty,d}R_{L_b}X`$ converge weakly to $`Z_d`$, which has half the original bank *amplitude*, the projected inlet on each pair and zero elsewhere. If $`E_0>0`$ then

**(7.1)**

```math
(Y_b\ \text{has a strong limit})\quad\Longleftrightarrow\quad L_b/P^2\longrightarrow0 .
```

The limit, when it exists, is $`Z_d`$. For $`E_0=0`$ strong convergence holds at every such depth. The integrated results give weak convergence, the defect estimate and sufficiency. Necessity and the empty-bank statement also have Lean proofs in the separate *research draft* (D), H22.

**Proof.** 
The rate computation gives $`P^2(1-r_b)\to16`$. For $`x\ge0`$, $`k\ge1`$ and $`x/k\le1`$, the native Euler estimate is
$`0\le e^{-x}-(1-x/k)^k\le x^2/k`$. Apply it to $`x=N_b(1-r_b)`$. For the score, separate the initial $`\min(b,N_b)`$ entries. The fixed inlet tail has vanishing energy. The later bank contribution on the chosen axis tends to half the emitted energy by the signed moment estimate. The arithmetic rate is dimensionless. Taking $`N_b=b`$ already recovers the entire limiting inlet term.

> **Lean H21** · N [`euler_error`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/NativeEuler.lean#L313) · N [`scaled_rate`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/NativeEuler.lean#L364) · N [`scaled_exists`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/NativeEuler.lean#L406) · N [`scaled_positive`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/NativeEuler.lean#L486) · N [`reduced`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornReadout.lean#L121) · N [`two_times`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornClock.lean#L40) · N [`contrast`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornClock.lean#L98) · N [`covered`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornWindow.lean#L48) · N [`finish`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornWindow.lean#L132)

For (ii) test against fixed packets, then approximate a fixed vector by packets. The missing term is invisible weakly. Its size is fixed by the distance calculation. Whenever $`g_b(L_b)\to g`$,

**(7.2)**

```math
\mathcal E(Y_b-Z_d)\longrightarrow g E_0/4 .
```

At subquadratic depth $`g=0`$. Otherwise $`L_b/P^2\ge\epsilon>0`$ along a subsequence. By compactness of $`[0,1]`$ pass to a further subsequence with $`g_b(L_b)\to g`$. Monotonicity and the Euler estimate at depth $`\lfloor\epsilon P^2/2\rfloor`$ give $`g\ge 1-e^{-8\epsilon}>0`$. For $`E_0>0`$, (7.2) now excludes strong convergence to the only possible limit $`Z_d`$. This argument also covers an oscillating depth ratio. The constructive draft proves eventual bounds directly, without selecting a subsequence. For $`E_0=0`$ the bank term vanishes and the inlet tail tends to zero.
∎

> **Lean H22** · N [`weak_cut`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornWeak.lean#L106) · N [`distance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornDistance.lean#L86) · N [`cut_error`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornDistance.lean#L113) · N [`subquadratic`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornConclusion.lean#L78) · N [`geometric`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0270/BornConclusion.lean#L86) · D [`eventually_below`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/BornThreshold.lean#L52) · D [`classification`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/BornCriterion.lean#L53) · D [`zero_bank`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/BornCriterion.lean#L108)

**Where the quarter goes**

The weak bank amplitude is one half, so its energy is $`E_0/4`$. The late bank contribution to one terminal score is $`E_0/2`$. At very large depth the difference of $`E_0/4`$ is exactly the squared norm left outside the weak description in (7.2). If the initial bank is empty, the depth obstruction disappears. A vanishing error for all fixed test packets would have missed this distinction.

For a positive rational time bin $`[\sigma,\tau)`$ the limiting dose is $`E_0(e^{-16\sigma}-e^{-16\tau})/2`$. An initial bin $`[0,\tau)`$ with $`\tau>0`$ includes $`B_d`$. In ordinary measure notation this is $`B_d\delta_0+8E_0e^{-16t}\,dt`$. The point mass comes from an increasing subquadratic number of contacts. An empty window has zero score. This measure describes energy. It assigns no probabilities to individual clicks.

> **Lean H23** · D [`cumulative`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/BornCriterion.lean#L72) · D [`bin`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/BornCriterion.lean#L81)

Why does this calculation give equal bank shares when Paper F obtains $`7/10`$ and $`3/10`$? The second experiment of F, §5.1 compares two adjacent phases. Its sibling example has the same limit by a separately derived moment. In the oriented adjacent comparison with the specified unit bank, the limiting difference is $`B_+-B_-+2/5`$. To cancel it one needs $`B_--B_+=2/5`$. Positivity gives $`B_-+B_+\ge2/5`$, with equality attainable on the minus inlet alone. For moving sites the general score theorem requires exhausting enclosing cuts, growing depths and windows, and convergence of the bank energy, window gain and incident mass on the chosen axis. The adjacent deficit bound uses its own long window and the prescribed unit bank at every site. Interchanging the reference changes the experiment.

> **Lean H24** · D [`fixed_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/NeighborBalance.lean#L71) · D [`price`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/NeighborBalance.lean#L85) · D [`attained`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/NeighborBalance.lean#L94) · D [`terminal_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/NeighborBalance.lean#L147) · D [`moving_deficit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/NeighborBalance.lean#L259)

## 8 Differentiating a response in a moving plane

Fix a path of adjacent charts. For width $`Q`$ the angle parameter, double-step chord and positive angle magnitude are

```math
\lambda_Q=\frac{Q-1}{Q^3},\qquad
  d_Q=4\sqrt{\lambda_Q(1-\lambda_Q)},\qquad
  \theta_Q=4\arcsin\sqrt{\lambda_Q}.
```

The oriented double step is $`e^{-i\theta_Q}`$ in its own chart. It consists of four primitive sector reflections. The words transporting the chart and the double step within it are separate operations.

**ISOLATED CANDIDATE · CL-209**

Let a supplied primitive word $`C`$ move an old chart vector to $`u`$, within distance $`\eta`$ of the ideal final vector $`v`$. Let $`R`$ be the final double response. Compare the two quantities

```math
r(Ru-u),\qquad r(Ru-x_{\rm old}).
```

The first measures local response after transport. The second includes the displacement caused by transport itself.

**Proposition 2 · Transported increment**

For $`F(z)=r(Rz-z)`$ and any target $`w`$ with $`\mathcal E(F(v)-w)\le\varepsilon`$,

```math
\begin{aligned}
 \mathcal E(F(u)-F(v))&\le4r^2\eta^2,\\
 \mathcal E(F(u)-w)&\le8r^2\eta^2+2\varepsilon .
\end{aligned}
```

**Proof.** 
Subtract the two increments and apply the triangle inequality to $`R(u-v)`$ and $`u-v`$. Isometry bounds the norm by $`2|r|\eta`$. Add the approximation error and use $`(a+b)^2\le2a^2+2b^2`$.
∎

> **Lean H25** · C [`quotient_perturbation`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingPerturbation.lean#L48) · C [`transported_target`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingPerturbation.lean#L70) · C [`response_dist`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingR249Generator.lean#L81) · C [`quotient_perturbation`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingR249Generator.lean#L45) · C [`transported_generator`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingR249Generator.lean#L56) · C [`transported_target`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingR249Generator.lean#L74) · C [`matched_count_transport`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingCountGenerator.lean#L65)

For the matched count experiment let the reference width be $`P=n^2`$, $`n\ge2`$, and use $`r=1/d_P`$. The final lane must meet the width and rate bounds of the count comparison, including $`Q^2\ge n^3`$. For unit disk data the supplied ideal estimate is $`\varepsilon\le290/n^2`$. Since $`d_P\ge n^{-2}`$, a compiler tolerance $`\eta\le n^{-3}`$ gives $`588/n^2`$ for the squared error. The norm calculation gives the sharper $`(2+\sqrt{290})/n`$ directly. A uniform word on a prescribed finite window and an interleaved version on the actually evolved data are available. The precision budget must apply to the cumulative error. This gives no cost in physical ticks for implementing the word, and no simultaneous moving synthesis for an arbitrary bank of lanes.

> **Lean H26** · C [`local_count_generator`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/CountGeneratorBank.lean#L126) · C [`common_count_difference_quotient`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/CountGeneratorBank.lean#L268) · C [`actual_successor_generator`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordGenerator.lean#L32) · C [`actual_window_matched_count`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordGenerator.lean#L104) · C [`interleaved_error`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordGenerator.lean#L173) · C [`uniform_interleaved`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordGenerator.lean#L204) · C [`actual_interleaved_matched_count`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordGenerator.lean#L244)

### 8.1 The raw difference can diverge

Let $`j`$ and $`j'`$ be adjacent normalized detail vectors. Both old chart columns lie in the next base anchor. The new detail belongs to its orthogonal complement. Thus $`j'`$ is orthogonal to the old plane and $`\mathcal E(j'-j)=2`$. In contrast, the actual final round satisfies $`\|Rj'-j'\|=d_Q`$. If $`\|Cj-j'\|\le\eta`$, then

```math
\|RCj-j\|\ \ge\ \sqrt{2}-\eta-d_Q .
```

The native lower estimate for the squared raw quotient is $`r^2\mu_0^2`$ whenever $`\mu_0\ge0`$ and $`\mu_0+\eta+d_Q\le1`$. With fixed positive $`\mu_0<1`$ and vanishing chords and tolerances this diverges as $`|r|\to\infty`$.

> **Lean H27** · C [`chart_in_next`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingDetailObstruction.lean#L65) · C [`next_detail_orthogonal_chart`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingDetailObstruction.lean#L82) · C [`moving_detail_sqdist`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingDetailObstruction.lean#L92) · C [`actual_round_chord_sq`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordObstruction.lean#L71) · C [`raw_full_round_gap`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordObstruction.lean#L102) · C [`raw_quotient_energy_lower`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordObstruction.lean#L133) · C [`actual_successor_raw_lower`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/MovingChordGenerator.lean#L45)

Analytically the orthogonal projections on the two full chart planes differ by one in operator norm. Apply their difference to $`j'`$ for the lower bound. The upper bound follows from $`-I\le P'-P\le I`$. They cannot be adjacent samples of a norm-continuous projection path on a compact interval with parameter steps tending to zero. The parallel transport in [avron] uses a norm differentiable projection family and a commutator with its derivative. The finite word comparison above supplies neither this hypothesis nor an adiabatic theorem.

## 9 Can an internal rate be used between regions?

Paper F uses $`D=u^2+v^2`$, $`J=u^2-v^2`$, $`T=2uv`$. For one unit mode the two directional reads are $`1\pm J`$ and their product is $`T^2`$. For two unit modes,

```math
(1-J_1J_2)^2=(J_1-J_2)^2+(T_1T_2)^2 .
```

This follows by substituting $`T_i^2=1-J_i^2`$. A relative velocity ratio requires a nonzero denominator. A positive clock requires an orientation, and a packet adds the determinant sum in Paper F, §8. The identity alone gives no common spatial coordinate.

> **Lean H28** · N [`current`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ModeClock.lean#L17) · N [`compareRate`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ModeClock.lean#L18) · N [`mode_shell`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ModeClock.lean#L79) · N [`rate_from_ports`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ModeClock.lean#L98) · N [`readings`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/RelativeClock.lean#L18) · N [`time_from_motion`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/RelativeClock.lean#L24) · N [`null_clock_product`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/RelativeClock.lean#L30) · N [`relative_pair`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/RelativeClock.lean#L82) · N [`packet_clock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketClock.lean#L62)

A second loss occurs when regions are pooled before their widths are examined. Give each atom nonnegative mass. In two regions write $`M_1,M_2`$ for the masses and prescribe $`u,v`$ with first moments $`M_1u,M_2v`$. A region of zero mass then needs no division. Let $`V_1,V_2`$ be the unnormalized centered sums about these centroids. For $`M_1+M_2>0`$ let $`V`$ be the centered sum about the combined centroid. Then

```math
(M_1+M_2)V=(M_1+M_2)(V_1+V_2)+M_1M_2(u-v)^2 .
```

Expand about the two centroids to cancel the linear terms. The quantity called `jointWidth` is $`(M_1+M_2)V`$. If each measured centroid is accurate within $`\epsilon\ge0`$, the absolute measured separation $`d>2\epsilon`$ certifies a lower bound $`M_1M_2(d-2\epsilon)^2`$ for the between-region term, after exchanging the two labels if needed. A single fitted rate cannot erase that term.

> **Lean H29** · C [`merge_width`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-290/9431e44bc0f94c2e8322de9ba2c86206/src/RegionalWidth.lean#L47) · C [`between_lower`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-290/9431e44bc0f94c2e8322de9ba2c86206/src/RegionalWidth.lean#L66) · C [`separated_lower`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-290/9431e44bc0f94c2e8322de9ba2c86206/src/RegionalWidth.lean#L87) · C [`observed_regional_lower`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-290/9431e44bc0f94c2e8322de9ba2c86206/src/RegionalWidth.lean#L109) · C [`gap_after_read_error`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-290/9431e44bc0f94c2e8322de9ba2c86206/src/RegionalWidth.lean#L132)

### 9.1 A contact law and a stricter phase test

For a pair of positive null components write $`x=(x_+,x_-)`$ with squared mass $`x_+x_-`$. Let $`t=x+y`$ be strictly positive in both components. Assume constructive apartness of $`t_-x_+`$ and $`t_+x_-`$, so that one is strictly greater than the other. Among outputs conserving $`t`$ and each labelled mass, this input has only the free output and the reflected output. The reflection is

```math
R_t x=(t_+ x_-/t_-,\ t_-x_+/t_+).
```

Indeed $`t_-x_+`$ and $`t_+x_-`$ have fixed sum by expanding the second mass, and fixed product by the first. They can only remain in place or exchange. Positivity of $`t_\pm`$ supplies the fitted boost with factors $`t_+/t_-`$ and $`t_-/t_+`$. Exchanging the null coordinates first and then applying this boost gives the displayed reflection on each input. For an approaching input the noncrossing condition selects this alternative. This is a kinematic selection under those conditions. No collision dynamics has been specified. The formula transforms covariantly under a common positive diagonal boost of determinant one. It need not extend to $`t_-=0`$. For instance take $`x=(1,a\delta)`$ and $`y=(1,(1-a)\delta)`$ with $`0<a<1/2`$. As $`\delta`$ decreases to zero the incoming limit forgets $`a`$, while the first reflected plus component is $`2a`$.

> **Lean H30** · N [`alternatives`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/Elastic.lean#L160) · N [`reflect_twice`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/Elastic.lean#L47) · N [`hard_contact`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/Elastic.lean#L206) · N [`reflect_covariant`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/Elastic.lean#L235)

The positive lattice band study (D) gives a stricter test. At width $`b`$ a unit spatial phase $`q`$ determines a real shift $`p_b(q)`$ and the positive energy $`e`$ with $`e^2=p_b(q)^2+m_b^2`$. The corresponding temporal phase is $`(a_b\operatorname{Re}q,e)`$ with the native cosine coefficient $`a_b`$. Hold fixed the two labelled widths, both phase products and the sum of shifts. For distinct widths the inputs are unchanged. At equal widths exchange is possible, and every additive observable given by the same function of width and mode has the same total. This is a restriction on that closed two-mode comparison. The reflection law conserved two other quantities. Applying both laws to a single apparatus would require a map preserving the two sets of data or extra channels carrying the discrepancy.

> **Lean H31** · D [`onBand`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/BandLock.lean#L158) · D [`native_lock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/BandLock.lean#L319) · D [`roots`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/BandLock.lean#L374) · D [`swap_if_changed`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/BandLock.lean#L388) · D [`exchange_requires_equal_width`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/BandLock.lean#L404) · D [`additive_lock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/BandLock.lean#L417) · D [`clock_lock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/BandLock.lean#L461)

### 9.2 The marked frame matters

Fix the marked real four-frame and the lifted unit action of the specified response spin representation. On that frame a self-adjoint linear operator commuting with this action restricts to a scalar. Killing the reference column forces that scalar to vanish. On the marked four-frame a Lorentz blade is skew for the positive energy pairing precisely when its three boost coefficients vanish. Assume the two chosen blades generate the entire indicated Lie algebra. A linear operator commuting with both then acts by a scalar on the frame. If energy skew, it annihilates that frame. These results condition on the frame and representation. They do not derive dimension or the choice of a time axis.

> **Lean H32** · N [`spin_clock_scalar`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0246/CR66c3a130HSpinClock.lean#L70) · N [`spin_commutes_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0246/CR66c3a130HSpinClock.lean#L85) · N [`spin_zero_lock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0246/CR66c3a130HSpinClock.lean#L102) · N [`h_lie_energy_skew_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205HLorentzClock.lean#L46) · N [`h_lie_commutant_scalar`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205HLorentzClock.lean#L184) · N [`h_lie_skew_commutant`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205HLorentzClock.lean#L244) · N [`h_lie_marked_boost`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205HLorentzClock.lean#L327)

On the binary arm the clock derivation of Paper G, applied to the represented boost and evaluated at the bottom mode, gives the next mode. That observable is therefore not fixed. For the finite cut clock the obstruction already holds at every cutoff $`n>1`$, even without the binary restriction. These are invariance tests. A covariant spacetime action imposes the separate conditions below.

> **Lean H33** · N [`h_arm_boost_clock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205HArmBoost.lean#L87) · N [`h_arm_boost_not_invariant`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205HArmBoost.lean#L104) · N [`h_arm_cut_boost_obstruction`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0244/CL205HArmBoost.lean#L113)

## 10 The cost of a spacetime interpretation

**ANALYTICAL COMPARISONS · NO NATIVE CERTIFICATE FOR THIS SECTION**

**Theorem 4 · Two opposite boosts**

Let $`x\mapsto\tau_x`$ represent the additive translation group and $`r\mapsto B_r`$ represent the additive rapidity group by linear isometries of a normed space. Let $`\Lambda_r`$ be the standard boosts in one fixed spatial direction, with $`\Lambda_{\pm r}e_0=\cosh r\,e_0\pm\sinh r\,e_1`$. Assume

```math
B_r\tau_xB_{-r}=\tau_{\Lambda_r x}
```

and continuity of $`B_r`$ at zero on every element. If the time orbit of $`a`$ under $`\alpha_t=\tau_{te_0}`$ is relatively norm compact, then $`\alpha_s a=a`$ for every $`s`$.

**Proof.** 
On the compact orbit closure a finite net shows that $`d_r=\sup_u\|(B_r-I)\alpha_u a\|\to0`$. Isometry gives $`d_{-r}=d_r`$. Put $`v_\pm=\Lambda_{\pm r}e_0-e_0`$. Covariance and two applications of the definition give

```math
\|\tau_{tv_\pm}a-a\|=\|B_{\pm r}\alpha_t B_{\mp r}a-\alpha_t a\|\le2d_r .
```

Now $`v_++v_-=2(\cosh r-1)e_0`$. For any fixed $`s`$ and $`r\ne0`$ take $`t=s/[2(\cosh r-1)]`$. The triangle inequality gives $`\|\alpha_s a-a\|\le4d_r`$. Let $`r\to0`$.
∎

In the binary complex comparison of Paper G, §6, every sector polynomial has an orbit parametrized by finitely many phases. Norm approximation by such polynomials and isometry give precompactness on the norm closure. A nonzero count transition therefore rules out that unchanged time law in a point-norm continuous covariant action. The estimate uses unbounded $`t`$ as $`r\to0`$. It places no such ban on approximations on a fixed time interval.

### 10.1 A common schedule on growing sets of probes

Choose the reference chord $`d_P`$ and use $`\lfloor t/d_P\rfloor`$ rounds for $`t\ge0`$, with inverse words for negative times. At arity $`Q`$ the ratio $`\theta_Q/d_P`$ is asymptotic to $`P/Q`$ when both widths grow. To simulate a finite part of the count $`D X_j=jX_j`$, choose

```math
P=n^2,\quad M=n^2\lfloor n^{3/2}\rfloor,\quad
 E_j=j/n^3,\quad Q_j=\lceil P/E_j\rceil\quad(1\le j\le M).
```

Embed the modes by $`W_n`$ into the negative-phase lines of separated rotations and supply a stationary line at zero. With $`V_n`$ the parallel double response and $`m_P`$ the signed round count,

```math
\sup_{|t|\le T}\|V_n^{m_P(t)}W_n-W_ne^{-itD/n^3}\|=O_T(1/n).
```

Indeed $`0\le E_j-P/Q_j\le E_j^2/P\le 1/n`$, $`E_j\le\sqrt n`$ and $`Q_j\ge n^{3/2}`$. The relative angle and chord errors are $`O(1/Q_j)`$ and $`O(1/P)`$. The final rounding costs at most one angle. Orthogonality turns the maximum phase error into the operator norm bound. This is a choice of separated lanes at each $`n`$. Moving all these lanes coherently between successive $`n`$ would require another construction.

### 10.2 Two masses with the same finite clock

Fix $`\mathfrak m=0`$ or $`1`$. Write $`j=kn^2+\ell`$ with $`1\le\ell\le n^2`$. For $`n\mathfrak m\le k<\lfloor n^{3/2}\rfloor`$, partition the positive-shell band $`[k/n,(k+1)/n)`$ into $`n^2`$ disjoint cells of positive measure, up to null sets. One may use $`n`$ equal polar and $`n`$ equal azimuthal intervals, giving angular diameter at most $`3\pi/n`$. Map $`X_j`$ to the normalized indicator of cell $`\ell`$. Use the measure $`\sqrt{E^2-\mathfrak m^2}\,dE\,d\Omega/2`$, and add a separate fixed vacuum line. Assign the cell momentum $`(E_j,\sqrt{E_j^2-\mathfrak m^2}\,u_\ell)`$ with a unit direction chosen in that cell. The finite energy discrepancy is at most $`1/n`$. The spatial discrepancy is at most $`\sqrt{2}n^{-1/4}+3\pi n^{-1/2}`$ by the square-root inequality and $`E\le\sqrt n`$.

Disjointness makes the cell indicators orthogonal. Together with the vacuum, their span has projections converging strongly to the identity, by approximation of compactly supported continuous functions as the mesh shrinks and the covered bands exhaust the shell. In the massive experiment put the remaining low modes in the orthogonal complement of those cells and assign $`(E_j,0)`$. Their projections vanish strongly, although their number grows. Extend the finite translation operators by the identity on the unused orthogonal complement. Thus the finite translation phases converge strongly on fixed tests, uniformly on bounded translation sets, to either shell representation. The same count spectrum supports inequivalent limiting mass squares on excitations. Spatial momenta and the shell boosts were additional choices. This argument gives no finite Lorentz representation on the truncated band.

### 10.3 Two classical measurements of a count

Even the classical geometry depends on the probes. On a growing ladder with lowering coefficient $`\sqrt j`$ and level spacing $`h`$, take the normalized coherent coefficients proportional to $`z^j/\sqrt{h^j j!}`$. Keep levels $`0,\ldots,N`$ and let $`h\downarrow0`$ with $`Nh\ge |z|^2+\epsilon`$ eventually for some fixed $`\epsilon>0`$. For fixed $`z`$, the untruncated count $`hj`$ has mean $`|z|^2`$ and variance $`h|z|^2`$. Chebyshev's inequality bounds the omitted mass by $`h|z|^2/\epsilon^2`$. Hence fixed continuous bounded functions of the count concentrate at that value. A moving lowering read $`\sqrt h\,a`$ also recovers the phase through its expectation $`z`$ up to the vanishing upper tail. At $`z\ne0`$ every fixed finite set of levels loses its weight. An eventually scalar observable of the binary arm then sees just its tail scalar.

For the fuzzy sphere [madore] use $`j/N`$ and a raising coefficient $`\sqrt{(j+1)(N-j)}/N`$ at $`0\le j\le N`$. With $`Z X_j=(2j/N-1)X_j`$ and raising matrix $`L`$, one obtains

```math
[Z,L]=2L/N,\qquad [L,L^*]=Z/N,\qquad
 Z^2+2(LL^*+L^*L)=(1+2/N)I .
```

Multiplication on each basis vector verifies all three identities including the ends. With coordinates $`L+L^*`$ and $`(L-L^*)/i`$ the last identity gives a sphere in a commutative limit. A count alone selected neither this taper nor the planar scaling. A full classical limit also needs an observable algebra and a convergence prescription.

## 11 What has survived?

An exact read recurrence survives loss of the hidden coordinate if one extra vector is retained. The complete three-turn classification survives transport between pins. The strong limit of a detector read depends on which depth grows with the coupling width. A generator comparison survives a moving chart only under quantitative control of the transport used here. To pass to a physical time one must identify the actual sequence of operations, the observations to be held fixed and the relative cost of transport and response. Keeping those choices explicit lets the energy, count and covariance tests constrain one another.

## References

- **[cartier]** P. Cartier and D. Foata. *Problèmes combinatoires de commutation et réarrangements*. Lecture Notes in Mathematics 85, Springer, 1969. [Authors' edition](https://irma.math.unistra.fr/~foata/paper/pub11.html).

- **[madore]** J. Madore. *The fuzzy sphere*. Classical and Quantum Gravity 9 (1992), 69--87. [doi:10.1088/0264-9381/9/1/008](https://doi.org/10.1088/0264-9381/9/1/008).

- **[avron]** J. E. Avron, M. Fraas, G. M. Graf and P. Grech. *Adiabatic theorems for generators of contracting evolutions*. Commun. Math. Phys. 314 (2012), 163--191. §2.1, especially equation (5). [arXiv 1106.4661](https://arxiv.org/abs/1106.4661).

## Sources and scope

**Place in the series.** The [Foundation paper](https://github.com/antaris82/b-ary_tree/tree/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper) supplies finite words and arithmetic. [Paper A](https://github.com/antaris82/CNNA-Research/blob/8b043507a002faa25fad26d32ff1ecc9f0985a18/evidence/chatgpt/cnna-paper-a-omega-merged/CNNA_Paper_A_EN.pdf) develops the energy space and sectors. B treats constructive logic and analysis, C the algebraic structures, [D1](https://github.com/antaris82/CNNA-Research/blob/2f9a29e5a8b808f4a0990abc1799fa0f4101ef0f/evidence/chatgpt/paper-d1-hs-5f770d23/CNNA_Paper_D1_EN.pdf) the spectral calculations and D2 the time evolution. We use [Paper E, draft R3.1](https://github.com/antaris82/CNNA-Research/blob/3c5a909fe846647f633da67c19603b675112b9cc/evidence/chatgpt/paper-e-r3-1-5f770d23/CNNA_Paper_E_R3_1_Lean.pdf) as the reference for the apparatus. F supplies the two reference experiments and distinguishes marks from doses. G, §§5--6 supplies the binary count comparison. The count used in §10 labels oscillator levels, distinct from geometric shell multiplicity in D1.

**Source revision.** [d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37).
See the [series plan](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PAPER_PLAN.md), the [interface register](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_INTERFACES.md) and [the regional studies](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/README.md), [the output study](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/born_reduction/README.md), [the boost argument](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/POINCARE.md) and [the scaling comparisons](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/LIMITS.md).

**Verification.** Lean 4.35.0. The native project uses its own number system without Mathlib. The separate comparison project uses Mathlib. Letters next to links identify source layers. A link can support one step of an argument. Mathematical reformulations, alternative proofs, physical interpretations and comparisons in prose have no blanket Lean certificate. The review archive maps each link to a source hash and declaration and distinguishes stored evidence from fresh checks. The three H22--H24 draft modules passed a separate host replay with aliases for integrated dependencies. The historical flat import chain fails on a duplicate declaration. The moving increment results use the isolated [CL-209 study](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-209/6978c425b8c2431099f988508ce0e561/REPORT.md). Its status is partial. There is no derivation of a preferred moving frame or a physical second.

**Editorial responsibility.** Jan Seeck, editor. Manuscript synthesis and code cross-check by ChatGPT (OpenAI). Formal contributions are attributed in the linked CNNA records. Claude and Dot reviewed both drafts. This edition incorporates their comments. It carries no release decision.
