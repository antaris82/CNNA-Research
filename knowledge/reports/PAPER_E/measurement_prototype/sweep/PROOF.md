# A fixed finite gain leaves a uniform gap

The main endpoint is [gap_settings](RobustGap.lean) in CNNA.PaperEEmpty. Both native layouts work for the same positive length and tolerance. No trigonometric oracle, real equality detector or all-time marking hypothesis is needed. The proof uses the existing real rotor on the calibrated orbit. It does not choose a complex structure.

## Quantifiers and assumptions

Take the ideal preparation, H10–H11, fixed nonnegative gain $K$ with $g=KP≥1$, fresh charged cells and the protected roll on old cells. The price $P=3033/1024$ is fixed. The native theorem names the lateral site g, distinct from the manuscript's normalized gain. Each train is finite. For any admissible captures in the two arms there exist common bounds independent of the transport, receiver delays, starting block and train length. In fact the bounds are chosen before the capture hypotheses.

$$
∃J≥1,\ 0<ε<1,\quad ∀n≥1,\ n+J≤m\ \Longrightarrow\
∃k∈[n,n+J),\quad
∀i∈\{A,B\},\ ∀t∈[4k+a_i,4(k+1)+a_i),\quad ℓ_{i,t}<1-ε .
$$

Here $ℓ$ is the projection weight of the actual fresh cell at its local tick, with sufficient stock through the corresponding corrected block. The alternating slots are in source order. The qualifying blocks can differ between settings. Full releases and every single-cell cut at or above $1-ε$ are absent in that block. Arbitrary lower cuts, summed outputs, changes to the state law and perturbations of the rotor are outside the conclusion.

## Proof dependencies

1. [SmallReturn](../recurrence/SmallReturn.lean) gives a positive index with both components close to identity by finite subdivision. [StrictFirst](../recurrence/StrictFirst.lean) turns absence of exact returns into strict separation via the rational first coordinate.
2. [RotorBound](RotorBound.lean) adapts the private stereo chart lemmas of the earlier Stereo module and proves a finite bound uniform in the starting direction. If $(a,b)$ advances the chart orbit with $0<1-a≤1/32$, then $w=1+x≥1/4$ confines $Y/w=by/w$ to $[-1,1]$ while increasing it by at least $(1-a)/32$ per step. The proof clears denominators. [RotorVisits](RotorVisits.lean) repeats the argument on the antipodal orbit. ElasticPort.summed identifies the chart with the actual signed deviation of the cumulative dose.
3. [HalfGrid](HalfGrid.lean) chooses a half-grid value near the target and a base at most four blocks later. [Traversal](Traversal.lean) uses an even stride to preserve the half-grid residue. The stride prevents jumping over the target strip. [UniformSweep](UniformSweep.lean) proves Covers uniformly in the initial endpoint and the offset. The exact counting route uses [finite_empty](../recurrence/FiniteEmpty.lean) and [H11Uniform](../algorithm/H11Uniform.lean). See the [algorithm map](../algorithm/PROOF.md).
4. The stronger route calls coverage at **twice the gain** to leave headroom in the inequalities. The detector still runs at $K$. Write $δ=4e$. At the start of a window of length $B$ take $d=M_A(k)$. Tracking gives $0≤d≤W_A(k)$. Coverage finds $j$ in this window and an integer $l$ with $W_A(j)=d+l+v$, $4e≤v$, $4gv<1$.
5. [RobustRun](../recurrence/RobustRun.lean) tests each of the two parts separated at $j$. If it does not return a strict gap, each part of length $s$ admits integer allocations $x+y=s$ with mass increases at least $x-e,y-e$ since $2Bε≤e$. These are only lower bounds. On the first part necessarily $ΔM_A≥x+v$. Otherwise $0<v+x-ΔM_A≤v+e<1/(2g)$, congruent to the new residual modulo one. That residual belongs to $[1/(2g),1]$. [RemainderGap](RemainderGap.lean) applies changed_offset with offset $d-e$ and displacement $v+e$. [MassHit](MassHit.lean) uses the barrier on the actual receiver.
6. [Stretch](Stretch.lean) adds the two parts. Either a strict gap occurs or the pair gains at least $B+v-3e≥B+e$. Repeating $h$ times with $he>2$ would contradict pair tracking, so [RobustGap](RobustGap.lean) gives a witness. One harmless extra block guarantees a positive stated length.

## Explicit bounds and limits

The [integer check](../numerics/chord_integer.py) uses a separate analytic sweep with $a=1/(2g)$, $a/4<v<3a/4$, $e=a/16$, $ε=e/(2B)$ and $h=⌊2/e⌋+1$. Then $v+e<a$ and $v≥4e$ suffice for the preceding argument. This yields $Bh=12900$ and $ε=1/12800$ for $g=2$. These numbers are manuscript bounds checked with integer arithmetic, not values extracted from Lean. The sharper lengths for absence of exactly full releases use the [two-arm partial-mass argument](../numerics/Recurrence.md).

The native existentials are propositions. The [finite arithmetic algorithm](../algorithm/PROOF.md) is a separate definition with a proof tying it to the tape. Its efficient evaluation is a different question.

## A test of the response variable

[DimResponse](DimResponse.lean) removes the restriction to the ideal input for a separate experiment. At fixed $KP≥1$ take any $0<T≤1$ with $KPT≤1/2$. Every used cell has $ℓ≤3/4$ at every tick and each arm has asymptotic mean projected increment $T/2>0$. The input $q=(r,-r)$ with $r=1/(2KP)$ realizes this range. The result uses arm_rate along consistent finite prefixes and captured_gap on bank data. It supplies neither laboratory stationarity nor a state-to-source map.

In [post 17](https://www.astronews.com/community/threads/a-qft-based-quantum-universe-without-many-worlds.12619/post-157188) Stör distinguishes the program, its open tasks and its hypotheses. See [Neumaier and Stör, §§4.3–4.4](https://doi.org/10.3390/e28111265). Test the same response variable in the single-run dynamics and the reduced process. On an admitted positive-intensity stationary source a two-output counter above this cutoff misses the DRP normalization. If the outputs are incomplete, explicitly model any further outcomes. A fixed-ray linear law for projected weights alone does not establish a stationary event process or additivity on mixtures.
