# Logic at the clock limit

Paths below refer to CNNA `b958a992e8235a604a8268c74121b111e19ee896`. The source statements are distinct from the analytical clock tests proposed here.

## What changes between stages?

A finite experiment can still have an input in `TreeR QStar` or a vector in a completion. Bounding the number of response steps alone does not make those data finite. For a finite protocol specify the finite parts of the names read, the precision and a bound on the uninspected tail. For the limiting construction retain these bounds, the embeddings between stages and a common time calibration. Passing to ordinary real or complex analysis changes the available reasoning. It does not show convergence to classical mechanics.

For rays over a decidable alphabet with two distinct labels, write $D(r,s)$ for a witnessed differing index. The following are universal **propositional** equivalences. They supply no general executable test.

| Statement for every pair of rays | Strength | Corresponding question for every scalar defect $d=x^2$ |
|---|---|---|
| $r=s\ \lor\ r\ne s$ | WLPO | $d=0\ \lor\ d\ne0$ |
| $r\ne s\Rightarrow D(r,s)$ | Markov's principle | $d\ne0\Rightarrow d>0$ |
| $r=s\ \lor\ D(r,s)$ | LPO | $d=0\ \lor\ d>0$ |

For Boolean streams, WLPO decides the all-false proposition, Markov's principle removes double negation from existence of a hit, and LPO gives a hit or the all-false branch. See `Foundation/Completions/TreeAnalysis/RayDecisionPrinciples.lean` lines 90–135. The actual signed pairing on the marked frame gives $2d$ for the calibrated pair. The scalar equivalences are in `PHASE_III/Phase3_0204/FoilSkyLogicalCalibration.lean` lines 90–146.

## Two positive clocks with a controlled discrepancy

As a **control**, prescribe binary arm rates $1$ and $1+d$ in [CL-203](../PAPER_G/dynamics/GLOBAL.md), with the same positive complementary energy. Identifying the defect with a rate change is an added rule. Both generators are nonnegative and have the same simple zero eigenspace. On $a=|X_1\rangle\langle X_0|$ the flows have relative phase $e^{itd}$. In the ordinary complex model their derivatives at zero differ by $id\,a$. The table applies directly to **rate comparison** in native scalars by subtracting one. It need not apply to a restricted clock family with a derived identity.

Take the first-hit name $x_m$ equal to zero until the first success $j$, then $2^{-j}$. Its modulus is the identity even when no hit has yet appeared. See `Foundation/Completions/TreeAnalysis/ApartnessStrength.lean` lines 184–185, 234–277 and `DyadicPrecision.lean` lines 72–106 in the same directory. The analogous delayed record obstruction is formalized in `PHASE_III/Phase3_0198/GenesisDRPRecordLogic.lean` lines 181–215. After an all-zero prefix through $m$, every continuation gives, in the comparison model,

$$
\sup_{|t|\le T}\|\alpha_t^{1+d,b}(a)-\alpha_t^{1,b}(a)\|
\le T\,4^{-(m+1)}.
$$

This follows from $|e^{iu}-1|\le |u|$. Yet a hit at $j=m+1$ gives distance two at $t=\pi4^j$. The zero continuation gives zero forever. Uniform control on every prescribed bounded interval thus coexists with the failure of every fixed prefix to certify exact agreement. The estimate concerns one transition. Higher modes multiply the frequency difference by their index.

## A constructive target for the common limit

Under `Interfaces/LocalGlobalBridge/Rootless_Global/`, `G746BoundedEnergyTailTightLPO.lean` lines 68–114 equates the universal implication from bounded rational energy to tail tightness with LPO. For real potentials the converse from LPO there uses sequence lifting. In contrast `G766CompModulusDischarge.lean` lines 15–78 provides a route using an explicit modulus and representatives for one quotient sequence. Its general modulus selection uses LPO and unique binary choice as sufficient assumptions.

For one fixed finite set of probes and time window $T$, transport the outputs $F_n(t)$ into a common normed space. Exhibit a bound $\sup_{|t|\le T}\|F_{n+1}(t)-F_n(t)\|\le c_n(T)$ and an explicit $N(T,k)$ making every finite sum of these bounds from $N$ onward at most $2^{-k}$. Telescoping gives the required Cauchy modulus. For two clocks require also a cross-error tending to zero under the same identifications. Pairwise convergence after separately fitting time units cannot establish this. `CONTINUUM_RESEARCH/MATHLIB_BRIDGE/FoilCandidate/FoilChordClockRate.lean` lines 108–120 already gives a single phase estimate $4/p+4T/(3p^2)$ for $0\le t\le T$ with $p=n+2$. That bound compares directly to a target, so it needs no summability in $n$. An analogous estimate on common transported observables, with the normalization fixed by the response, remains open. Positivity on the forward cone, boost continuity and the classical limit require their own tests.
