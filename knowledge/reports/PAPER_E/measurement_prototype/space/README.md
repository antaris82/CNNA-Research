# Station coordinates, calibration and causal separation

These are statements in `CNNA.PaperESpace`. See manuscript §8, [the protected writer](../train/README.md) and [the CL-291 operator](../front/FRONT.md). The paper uses ordinary mode notation. Lean uses the existing completed Ω carrier, its Haar pairings, the native path integers and reals, and the 3+1 bilinear form of `CR270e0dabNullScreen`. No new scalar or complex structure is postulated.

## Start with the two end results

1. [UniformSign.calibrated_test](UniformSign.lean) is a pulse-ranging experiment. **One** reversible isometry is chosen before the source coordinates, delays and receivers. Measured nonzero fronts at two launches determine the two signed stations. A universal criterion decides when the two interval signs are forced over the entire specified class of projections. Here the two native coins coincide.
2. [OpticalMeter.reference_run](OpticalMeter.lean) is the finite measurement prototype. A **different** operator in the same family, with two identity coins, transmits every signed sample. Both settings have the same station cells. Changing the prepared vector implements the change of route. The solver preserves the corrected coincidence predicate and classifies all four pairs of early and late slots. The sign statement is independent of the predicates for a click. Only the conclusion about the marks requires the existing `Trace` hypothesis, discharged on the ideal trajectory and on sufficiently refined finite windows by the predecessor studies.

A point pulse tests the distance law on a specified transport operator. It cannot certify the behaviour of an arbitrary apparatus. In particular the dispersive coin need not transmit a train faithfully. In the ballistic case an isolated input with only a right-moving component would never reach the left arm. The extra directional preparation is essential.

## From measurements to coordinates

Write $F(j,i,t)$ for a vanishing cell at $i$ at every earlier step and a nonvanishing cell at $t$, from an isolated launch at $j$. For the rotor family with initial pair $(1,0)$, [first_iff](../front/FrontDistance.lean) yields

$$
F(j,i,t)\quad\Longleftrightarrow\quad t=|i-j|.
$$

The origin and orientation of the signed cell chart are conventional. Translating all sites is undetectable from their response records. The two-source protocol in [Ranging](Ranging.lean) fixes the references $0,-d$, with $d>0$. Given delays $r,s$ measured on the **same fixed cell** during each calibration, $s^2-r^2=2di+d^2$ determines the address. The constructive proof compares the two possible signs at each launch. It needs no division on the path integers. `stationary` compares a family of such tests. A constant pair of measured delays implies a constant sampled address. It assumes repeatable histories at each sample. It cannot recover arbitrary motion between calibrations.

For $M=m+d$, both stations are at distance $M$ in the first setting. Their second delays are $m$ and $M+d$. These four conditions force the addresses $-M,+M$ in [decoded](Ranging.lean). Neither the choice of cell chart, the two calibration launches nor the location of material detectors has been derived. The paper's experiment did not perform this ranging protocol.

## Conditions on the laboratory projection

[Fold](Fold.lean) calls a function $f$ causal when $0\le f(y)-f(x)\le y-x$ for $x\le y$. This is an assumption on one axial projection. It excludes backtracking on that axis and permits collapsed portions. For a common projected splitter require $f(-d)=f(0)$. The spatial endpoint coordinates in [SpaceMetric](SpaceMetric.lean) are $(f(i),0,0)$, in light-time units. Time is the cast of the iteration index, a chosen uniform parametrization.

- `flight` proves that every first arrival of the pulse test lies in or on the assigned forward cone. `site_line` gives the squared interval of successive samples of a fixed station. `covariance` proves invariance for differences after a common translation and a Lorentz transformation. This is a spacetime assignment to sample data. It supplies no representation of boosts as permutations of cells or ticks.
- [Routes.shorter](Routes.lean) proves $D=f(M)-f(-M)\le 2m+d$. Indeed the two endpoint distances from the common splitter are bounded by $m$ and $m+d$. [Ambiguity.sharp](Ambiguity.lean) attains this bound. For $m=d$ the single transport and same calibration histories admit three projections giving moved intervals $3d^2,0,-5d^2$. The alternative projections change the assigned baseline. A separately measured baseline removes this ambiguity.
- [UniformSign.uniform_iff](UniformSign.lean) fixes $m>0$ and zero relative slot offset. For **all** such projections with $D>0$, the balanced opportunities are spacelike and the shifted opportunities timelike iff $2m<d$. The converse uses the maximizing map. At equality the extremal map yields a null separation. For nonzero skew bounded by $e$, `sufficient` gives the robust condition $e<D$ and $2m+e<d$. The latter is sufficient, with no necessity claim for uncertain offsets.
- [Gate](Gate.lean) uses $d=50$, $33\le D\le34$, a unit offset allowance and a unit tick. `feasible` supplies an explicit chart at $D=33$ for every $m$. In [the worked example](check_routes.py), $m=7$ and $D=34$. These choices permit one endpoint to coincide axially with the splitter. Only the strict signs are claimed as the Lean result for the bracket. Numerical margins are elementary calculations checked separately.

## Linking the finite writer to the transport

The [protected train](../train/TrainBridge.lean) starts from a computed initial vector. [WriterRoute](WriterRoute.lean) reads its actual signed mouth samples, orders them as (right B, left A) and places them in the displaced two-component train via [FrontShift](../front/FrontShift.lean). `simultaneous` proves equality at **all** times with the single-mode sample from a fixed register address. It includes early darkness, the last nonzero input and the infinite silent tail. The match uses the directional component. The opposite component can pass through earlier. The two prepared vectors, operators and quadratic normalizations are distinct. A cell carries one copy of each sample. The writer stores two equal mode amplitudes. The detector functional multiplies the observed square by two to recover the writer's cut increment. No equality of the two systems' total energies or coupled unitary evolution is asserted.

[OpticalMeter](OpticalMeter.lean) integrates from round one. `first_at` requires a positive initial weight on that arm, and gives $3+a$ for delay $a$. `calibrated_value` recovers the full contact credit. `identical` identifies the block predicate under maximal payment. `corrected` pairs B at $k+1$ with A at $k+1+\ell$ and admits any lag whose two blocks are inside the trace. Combining it with [TrainLag](../train/TrainLag.lean) transfers the three limits on the increasing sequence of finite preparations. No gate derived in seconds or universal detector decision follows.

## Checks against the optical experiment

[Guerreiro et al., pp. 2–4, Figs. 2–7 and Table I](https://arxiv.org/pdf/1204.1712) report approximately 10 m between detectors and a 10 m, 50 ns delay loop. Removing it from A and inserting it at B changes the nominal B minus A propagation offset by 100 ns for fixed other delays. The matching accuracy, the acquisition window, the detector jitters and electronic offsets are separate parameters. The 33–34 light-ns bracket and one round per ns are our example. The report gives no measured interval for the abstract parameter $m$.

Run `python3 space/check_routes.py` from the package directory. The script reconstructs a ten-block source by the inverse port, runs the forward contacts, then propagates both translated fields with the two primitive layers. An exact finite calculation checks all 2,047 anchors with 25 extra blocks. A second calculation rotates the signed input amplitudes and pays the two subcontacts in order. The checks compare every arm and occupied slot. At lag 25 there are 506 ordered block pairs and 193 matching early/late slots. [uncorrected](OpticalMeter.lean) proves the indexing identity $4\cdot25=2\cdot50$ for every block and common slot. The two counts are computational checks. They assume the illustrative four-round, one-ns-per-round protocol. No arrival in the model is identified with a photon, a herald or a measured avalanche.

## Next discriminating proofs

1. Supply a dynamical material probe or an operational ranging protocol for the **same** carrier with back-action. Test invariance under changes of chart and derive a baseline or a tighter family of allowed projections from additional observables. Distinguish distances along a guide from ambient separation.
2. Construct a locally supplied source with an energy ledger, a stationary receiving system and finite sensitivity. Bound the delay between a nonzero response and the first threshold transition. The exponentially small front is a counterexample to identifying those times in general.
3. Derive a common clock, time resolution and timing error bound for source, herald and receivers. Include missed trials, multipair events, jitter, dead time and the assignment of overlapping gates. Compare corrected and uncorrected point processes before using laboratory coincidences as a test of H6.
