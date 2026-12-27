# Independent observers, a common orbit and the two limits

Open Paper G research with H and E tests, 27 December 2026. ChatGPT is the proof author. Parent revision b81e19c3153ae1a82ed03e81e2de30e5c366ef00. The existing claim and earlier checkpoints are recorded in [REPORT.md](REPORT.md).

## Main result

[JointLimit.lean](JointLimit.lean), theorem `CNNA.FoilObserver.diagonal`, combines a fixed completed world, a strict finite history of competing parent and child responses, independent finite reductions and the actual two-tick adjacent foil read. For every requested dyadic accuracy it supplies a finite set of required edges and a lower bound on the arity index. Every duplicate-free finite cut containing those edges gives the same strict word, uniquely among words of that length. For every sufficiently high arity and every permitted child, its normalized two-sample increment estimates the **full evolved world's transverse component at that probe** at the requested accuracy. The native statement clears the positive denominator.

Three restrictions matter. The history is finite and strict for the specified cost. The two samples evolve the same initial reduction without intermediate truncation. The target probe can move with arity. No global selection law, fixed nonzero limiting field or observer-independent physical clock follows from these quantifiers.

**The fixed-world test sharpens this conclusion.** For every specified path of child labels, the native adjacent transverse probes have unit norm yet converge weakly to zero. Under the same coverage and strict-history conditions, even the chord-normalized increment tends to zero. The exact moving-state countertest and hypotheses are given below.

## What occupies the same world

We use the existing named Haar energy completion at any reference node p, with its real pairing B. The point p pins a representative. We do not add an external observer. An observational restriction is either an actual finite edge projection or an anchor projection with a signed test in this same space. An anchor can have infinite rank. Neither representation constructs an autonomous physical observer with a memory and a control circuit.

The static rootless tree, its directed edges and its depth coordinate are retained. The labels of outgoing edges range over TreeN. The adjacent chart parameter b indexes the finite arity b+2. Neither this parameter nor the signed depth coordinate counts response steps. The parent U and rebased child V are JoinedStar.W0 and W1 at the existing binary parent. They are isometries on the completed space. Periods of their action do not introduce directed cycles in the static tree. Successive adjacent charts at unbounded arities and a single pair of interacting stars answer different questions.

## Five independent directions are forced

Use R = Interleave.lost at child i, X = UR − U²R, Y = UX, T = U²X. The earlier StarTriangle and JoinedTriangles give the two three-cycles through X and a common reflection. In particular E0 R = 0, D1_i R = 0 and keep R = 0. None of those equalities sets R to zero. Define

$$
E=X+VX+V^2X,\quad P=Y-T,\quad P'=V^3P,\quad Q=VX-V^2X.
$$

[FiveDirections.lean](FiveDirections.lean) proves that the coefficient map for $(X,E,P,P',Q)$ is injective (`five`). Every real linear carrier containing X and invariant under U and V contains its whole image (`forced`). This already holds before closing the span. It gives a lower bound of five on the real dimension of the smallest common closed invariant carrier. No upper bound or invariant five-dimensional truncation is claimed.

[SiblingProbes.lean](SiblingProbes.lean) and [OrbitReadout.lean](OrbitReadout.lean) derive the following rows. Take the other binary sibling j. Write W for ReverseRead.witness at i and W' for that at j. Write R' for the lost packet at j, $s=2\,\mathrm{out}$ and $g=B(R,P)$. Both s and g are nonzero.

| Signed test | X | E | P | P' | Q |
|---|---:|---:|---:|---:|---:|
| W | s | 0 | 0 | 0 | 0 |
| W' | −s | −3s | 0 | 0 | 0 |
| R | 0 | 0 | g | −g | 0 |
| R' | 0 | 0 | −g | −g | 0 |
| Q | unrestricted | unrestricted | unrestricted | unrestricted | nonzero squared norm |

The formal argument needs only nonvanishing in the last entry. The sibling support proof extends the narrow D1 test to the deeper packet support. Three turns flip the i read and preserve the j read. After the first two coefficients are known, the next pair supplies the difference and sum of the two parent coefficients. Definiteness and the distinct child images settle the fifth. The code proves equality recovery from five exact signed tests on this span. Arbitrary components outside the span can affect these same tests. No available laboratory access to every test is assumed.

## The order defect survives a globally skew extension

The earlier phase was $\rho(W-W^2)$ with $3\rho^2=1$. The three-cycle identities apply to particular vectors. The sixth powers are the identity on the completion, since the cubes are involutions. [SkewOrder.lean](SkewOrder.lean) studies the explicitly chosen extension $K_W=\rho(W-W^5)$, the difference between forward and inverse turns. It proves skew-adjoint pair identities on the whole space and agreement with the old phase on X for each move. We do not assume uniqueness of the extension.

With $C=K_VX\ne0$, the signed exterior probe gives

$$
B(R,K_U K_V C)=\rho B(C,C)\ne0,\qquad B(R,K_V K_U C)=0.
$$

Indeed $B(R,K_U z)=-\rho B(X,z)$ and $B(R,K_V z)=0$ for every z. Thus the commutator and the anticommutator both survive this test. Also $K_V^2Y\ne -Y$. These are operator combinations of words. They are not an assertion that the scheduler physically applies a subtraction of two histories. The pair fails the direct test for two anticommuting quaternionic imaginary units. This leaves restrictions, distinct generators, other Clifford forms and the earlier split, octonion and Zorn constructions open. A dimension count alone cannot identify any of them.

## Two cuts and the infinite complement

[ObserverCuts.lean](ObserverCuts.lean) distinguishes three statements.

1. For any two finite lists of directed edges, any world x and any index bound, there is a higher outgoing edge at p whose unit vector can be added to x without changing either projection. The co-transported unit test sees exactly a unit difference after every common finite response word. This is a counterexample to injective finite edge observations. It compares two possible states. It does not assert that a particular fixed local instrument will later see every missed direction.
2. Keep x fixed. For an input anchor A, output anchor D, signed probe z, residual $Q_A=I-P_A$ and ordered response $W_w$, the exact error of an initial reduction is

$$
B(z,P_D W_w x)-B(z,P_D W_w P_Ax)=B(P_Dz,W_w Q_Ax).
$$

Its absolute value is at most $\|P_Dz\|\,\|Q_Ax\|$. Neither anchor need contain the other. The result retains the entire residual. Its value can vanish. Two reductions tested against the same output differ by at most the sum of their bounds. Different output tests need a separate comparison map.
3. On the adjacent foil the whole-state result is sharper. [FoilObserver.lean](FoilObserver.lean) pulls the actual cut read back by the inverse phase. For $u=\mathrm{r249Eta}$, $v=J_{b,c}u$, $q^n=(a,d)$, the signed output at arbitrary x is $aB(u,x)-dB(v,x)$. Pre-projecting to the base loses exactly $-dB(v,x)$. If $d\ne0$, the initial and later signed readings determine both components. The paths in the orthogonal complement of this particular pair stay invisible to that read at fixed chart. [EchoContrast.lean](EchoContrast.lean) gives the energy difference $-4ad\,B(u,x)B(v,x)$ for opposite transverse signs at the same first coordinate, including the exact zero-product criterion. Squaring can erase the sign.

## Bottom to foil

The first completion uses G546–G550, with finite edge coordinates and projections from G592–G593. A finite list in a completed space may still have real rather than rational coordinates. The new proof concerns finite observation and strong approximation inside this named completion. It does not assume that one rooted directed union is dense. G530–G531 explain the danger of that inference.

For a duplicate-free finite list F the squared norm of the omitted vector equals total energy minus the energy on F. [UniformFoil.lean](UniformFoil.lean) derives this from actual edge drops and projection laws. G550 supplies convergence along the canonical exhaustion. [IndependentCuts.lean](IndependentCuts.lean) proves decrease of the omission under inclusion, then transports the estimate to **all** duplicate-free extensions of a finite core. Any two sufficiently rich cuts may have incomparable additional edges. The witness core may list a requirement twice. Membership is what matters, and `possible` proves that every sufficiently late canonical exhaustion contains it.

For fixed x and any common finite word, isometry preserves the input error. If the branch rule is recomputed, the comparison uses the lower complementary energy after the proposed move. In `Alternate.execute` the tail executes first, false applies U and true applies V. The comparison gap varies by at most $2(\|x\|+\|y\|)\|x-y\|$, uniformly after common words. Each strict comparison has room for a small dyadic error. A finite induction collects the required edges. The result `independent_lock` removes the earlier need to supply a separate margin for each cut. A zero gap, an infinite decision horizon or fresh projection after every move lies outside the proof. StrictHistory.need_margin already exhibits a positive-cost tie. An observer restricted to a proper non-exhausting family may never contain the required core.

## Foil to continuum

Write $\Delta_n(x)$ for the evolved signed sample minus the initial signed sample and $h_n$ for the norm of the difference of the two pulled probes. [ChordTransfer.lean](ChordTransfer.lean) identifies this norm with NativeChord.chord of the phase power. Cauchy–Schwarz gives

$$
|\Delta_n(y)-\Delta_n(x)|\le h_n\|y-x\|.
$$

For the orientation $-\operatorname{Im}(q^n)\ge0$, the native tangent bound on the inverse phase yields

$$
|\Delta_n(y)-h_n B(v,x)|\le h_n(\|y-x\|+h_n\|x\|).
$$

[DoubledFoil.lean](DoubledFoil.lean) discharges orientation at two ticks for every admitted b. For $\lambda_b=(b+1)/(b+2)^3$, the identity is $h_b^2+(4\lambda_b)^2=16\lambda_b$. The chord is strictly positive by the adjacent angle defect. If $b\ge 2^{k+2}$, then $h_b\le2^{-k}$. This is a sufficient bound, with no optimality claim. Two ticks avoid the one-step phase close to a sign flip.

For a full-world strict word w let $y=W_w x$ and $y_F=W_w C_Fx$. The diagonal estimate gives

$$
\forall x,i,w\text{ strict},k\quad \exists L,j\quad
\forall F\supseteq L\text{ finite without duplicates},\ b\ge j,\ c\in\mathrm{Child}(b+2),\quad
\left|\frac{\Delta_{2,b,c}(y_F)}{h_b}-B(v_{b,c},y)\right|\le 2^{-k}.
$$

Here F is a list of observed edges. The same F reproduces w. The factor h is positive and the Lean theorem keeps it on the right without division. This is a joint accuracy statement with separate bounds for the two refinements. It avoids requiring $\|x-C_Fx\|=o(h_b)$ when the same omitted state evolves coherently. If independent sample errors are $e_0,e_2$, a further term $(e_2-e_0)/h_b$ remains. Worst-case errors of size $h_b$ can leave a constant bias. Correlated equal offsets cancel.

The existing continuum comparison in FoilCandidate/FoilChordClock.lean and FoilRegionalLimit.lean uses a fixed coordinate z embedded in moving charts. Its doubled read and rate match these signs. Our x stays fixed in the native Hilbert space, and the target $B(v_{b,c},y)$ can vary. A second native proof below resolves this target for the specified protocol. FixedCarrierClockLimit and FixedChordWeak concern different families with specified compatibility and scaling. We have not exchanged those families or inferred strong convergence from a weak test. No external Mathlib build is part of this checkpoint.

## The moving transverse test has a zero weak limit

The moving target in the preceding theorem can be settled for the actual native adjacent chart. [TransverseTail.lean](TransverseTail.lean) gives a second calculation using the two nested projections at p, one for arity b+2, the next for b+3. If $v_{b,c}=J_{b,c}u_{b,c}$, then

$$
\|v_{b,c}\|^2=1,\qquad P_b v_{b,c}=0,\qquad P_{b+1} v_{b,c}=v_{b,c}.
$$

The lower identity is spectral transversality. The upper one follows because both terms of the defining commutator land in the larger anchor. The child anchor has that larger arity at a descendant one edge away. Thus different arity layers give orthogonal unit tests, independently of their child labels. This concerns directions available in the completed ambient space. It does not put all of them in the orbit of the binary seed X.

Orthogonality alone is not used as a constructive convergence principle. For a fixed edge outside the forward cone, the upper projection kills the edge unit. For an edge inside, the finite labels along the route and its own outgoing index fit in every sufficiently large arity. Project the edge unit at its own parent into that arity. This approximation is contained in the lower anchor at p, hence invisible to the transverse test. By RootLayer.root_residual its squared error is

$$
1-(1-1/(b+2))^2\le 2/(b+2).
$$

Cauchy–Schwarz gives decay against every fixed edge unit. FixedCarrierWeakExtension.all_tests then extends this to every fixed vector through finite edge sums and a common norm bound. This uses the named complete space, including edges outside the cut. In particular for every specified child path $b\mapsto c_b$ and fixed y,

$$
B(v_{b,c_b},y)\longrightarrow0.
$$

[FixedWorld.lean](FixedWorld.lean), theorem `fixed_world`, combines this result with the joint error certificate. For a fixed world, a fixed finite strict history and any specified child path, for each k there is a finite core and a threshold such that every duplicate-free extension F and every later b satisfy

$$
-h_b 2^{-k}\le \Delta_{2,b,c_b}(W_w C_F x)\le h_b 2^{-k},\qquad h_b>0.
$$

Thus even the normalized signed increment tends to zero under this protocol. The reduction can be different at every stage if it eventually covers each required core. For an arbitrary fixed evolved y the full-world conclusion follows directly from `tangent_error`, `double_small` and `weak_zero`. No rate uniform over the unit ball follows. In fact `moving_read` gives $B(v_{b,c_b},v_{b,c_b})=1$ at every b. Co-transporting a fixed nonzero chart ordinate changes the tested state as well. A unit signal in those coordinates and weak disappearance in one fixed state are compatible. This is a distinction between two protocols, with neither evidence for dissipation nor a general obstruction to radiation.

The next discriminating experiment should retain the same world and vary the observation protocol. Compare an actual transported detector window or a family of normalized sums with a single adjacent probe. A nonzero limit requires a separate mechanism. Even bounded sums supported entirely in late orthogonal layers deserve a decay test before a field interpretation. A time history whose length grows with b, moving reference nodes, a different observable or new driving require their own estimates.

## Consequences and review tasks

The first bridge uses energy convergence and finite coverage. The second uses a pulled difference, its vanishing norm and a first-order tangent comparison. The GF1–GF5 roles are recorded in [GF_FEEDBACK.md](GF_FEEDBACK.md). GF1 and GF2 motivate signed dual and pulled tests, GF3 and GF4 distinguish channel and source changes, and GF5 concerns a specified spectral comparison. These links do not turn an edge coordinate into a physical charge current. The signed pairing belongs to the dual read, while the evolution takes place in the completion.

- Claude should check the sibling sign table, the fixed versus moving quantifiers, the exact interpretation of a strict comparison, the distinction between the two adjacent operators and the joined orbit operators, and whether the physical claim can be split into independently reviewable mathematical subclaims.
- Dot can next test closure of the five-vector image under U and V by evaluating the unexplained residuals on the same probes and their orthogonal complement. One nonzero residual proves another direction. A vanishing table on five tests alone cannot prove closure.
- Use the fixed-world zero limit as a control when comparing two observers with different output charts and the detector's two independent times. The adjacent two-tick probe applied after w is a prescribed diagnostic. No rule has been derived forcing that diagnostic to be the next executed move.
- The scheduler, the local memory required to realize the tests, propagation and conserved gauge currents on overlapping regions, physical polarization, helicity and energy per occupation remain open. No result here singles out photons, gluons or electrons, or derives Maxwell or special relativity.

## Evidence

See [observer-build.log](observer-build.log), [observer-axioms.log](observer-axioms.log), [OBSERVER_PINS.sha256](OBSERVER_PINS.sha256), [observer_controls.py](observer_controls.py) and [observer-controls.log](observer-controls.log). The 3,332 scalar cases use exact rational pairs for the radical, supplemented by 49 signed inverse tests and 40 independent noise cases. These checks cover arithmetic and edge cases. They do not model the full tree. All native claims above rest on the Lean sources.
