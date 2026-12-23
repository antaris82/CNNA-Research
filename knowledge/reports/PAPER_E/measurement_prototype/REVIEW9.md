# Paper E · First full storage and the source clock

This is an unsealed study for independent review. Parent [766c4094](https://github.com/antaris82/CNNA-Research/commit/766c40944f8e5801d1476d4cf171ec81ade811f4) is Dot's variable-gap extension. All 234 parent proof files are unchanged. The four additions are in [fast9](fast9). No production or catalogue status is claimed.

[Paper, pp. 27, 31, 34, 39–40](CNNA_Two_Channel_Measurement_Prototype.pdf) · [TeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Checks](evidence/README.md) · [Open obligations](OBLIGATIONS.md)

## 1. Which time is needed?

H13 charges an additional update on every positive start. That cost belongs to its permission rule. H12 can already be in the first record mode on the admission tick. We ask for a completely settled receiver at every row boundary. A ready cell or a fully stored cell is settled. A cell of intermediate weight is not.

Let the positive cell price be $P$, gain $g=KP\ge1$, renewal gain $\kappa>1$, received cumulative energy $Y$, and $j$ the current settled count. Admit a single increment in $[0,P]$. With $v=Y_{\rm new}/P-j-1$, either $v\le0$ and no fresh cell starts, or $0<v\le1$. In the latter case the admission weight is $\ell_0=1-(1-gv)_+^2$. The positive-part convention is $x_+=\max(x,0)$. A silent update sends $\ell$ to $1-(1-\ell)(1-\kappa\ell)_+^2$.

| Claim | Exact Lean entry points in CNNA.PaperEPadding |
|---|---|
| Zero silent updates are allowed exactly when the post-contact tape is settled, given a settled tape and the dose cap. | [FastAdmission](fast9/FastAdmission.lean), stored_fresh_iff, immediate_iff, fast_transaction |
| The first record vector is reached on admission iff $gv\ge1$. For a start and $\kappa\ge1$, settlement after $d>0$ silent updates is equivalent to $\kappa\ell_{d-1}\ge1$. | [FastOptimal](fast9/FastOptimal.lean), first_record_iff, stored_renew_iff, fast_optimal |
| The test uses the received dose, count and local cell orbit. The cold branch permits any pause, including time required by the other arm. | [FastRows](fast9/FastRows.lean), testRow, tested_release, hot_test_iff, fast_rows |
| A common schedule satisfying these row tests gives the actual stored counts and full slots in both delayed arms of a single run. Late counts add to $k$ at zero-based block $k$. | [FastRun](fast9/FastRun.lean), fast_used, fast_one_run |

The proof of necessity follows the actual active cell through the older elements. Its positive output excludes the ready state. If the last renewal fails its test, both factors in the remaining fraction are strictly positive. No binary output has been assigned to a partial cell.

**Quantifiers.** The sufficient test checks each integer $j$ in the closed interval $jP\le Y_{\rm old}\le(j+1)P$ at every input row, in each arm. This handles possible ties conservatively. The given rotation has interior positive contact weights, and initial zero permits only $j=0$. The cold branch also covers pre-arrival zeros. The local necessity statement applies to the actual count on an active row. The two-arm theorem assumes the product of these local tests, the specified ballistic transport, a prepared finite train and a common reserve of $a_A+a_B+\sum_t(1+d_t)$ ready pairs. It requires $K\ge0$, $KP\ge1$ and the tests. The stronger condition $\kappa>1$ is used for eventual completion and to select finite waits. The old H13 theorem and its capacity bound remain unchanged.

**Optimization scope.** By induction a settled prefix fixes both next counts independently of the earlier waiting times. Hence selecting the larger first completion wait is pointwise least on the nominal train among schedules inserting zeros after each unchanged input row and requiring settlement after each such interval. This last minimization is a paper corollary of the local equivalence. There is no optimality claim with overlapping active cells, incomplete reads, a modified packet sequence or a different gain. Preparing this schedule requires knowledge of the train. Neither the source timing nor H12 control is derived from passive reception.

**A timing corollary on paper.** For the nominal sequence, assume settlement in both arms at every corrected row boundary, $1\le g<337/81$, $\kappa>1$ and the same four original rows per block. Each new record belongs to a distinct block. From a preceding block end it takes at least three ticks to admit the next early sample and four to admit the late sample. The earlier balance is below one and the early dose is at most $81/337$, so an early start has $gv<1$. It cannot complete on admission. The corrected separation is therefore at least four ticks for any such finite schedule. The example reaches the bound at A78 and B82 in the shorter schedule. Overlapping contacts and an uncorrected laboratory comparison are outside this result. This clock argument is separate from the machine-checked local equivalence.

## 2. Finite checks distinct from Lean

The input, gains and ordering are fixed. The following calculations use the first 6,000 blocks, $q_*$ and $g=\kappa=2$. Execution needs Python 3.10 or later and the standard library. Run **python3 -B check_review9.py** in this directory to include the parent controls.

| Prepared cadence | Source ticks | Full A / B | Minimum corrected A–B gap | Equal raw labels at B delay +100 |
|---|---:|---:|---:|---:|
| Seven silent ticks after each early and late input | 108,000 | 2,999 / 3,000 | — | — |
| Earliest H13 permission | 34,384 | 2,999 / 3,000 | 4 | 166 |
| First H12 completion | 33,568 | 2,999 / 3,000 | 4 | 110 |

* [Independent integer test](numerics/pause_recheck.py) and [output](evidence/pause_recheck_9.log). The rotation uses $(c,s)\mapsto(c-21s,3c+s)$ starting at $(1,0)$ with denominator $8^k$. Each arm has weight $(1\mp s\sqrt7/8^k)/2$. The code bounds $\sqrt7$ by integer square roots and rounds every contact outwards. It reproduces both hashes of [Dot's earlier calculation](dot8-variable/variable_check.log) and replays both immutable schedules through [the H12 receiver](numerics/variable_check.py) at 96 and 192 binary places. Exactly 409 A and 407 B records reach unit weight immediately. The admission itself still costs one tick.
* **Perturbation class.** Assume both cumulative inputs stay within $5\cdot10^{-7}$ in units of $P$ of their own nominal values at **every tick**, including inserted silent rows. Before any activation the old tape is settled. Inactive rows are strictly subthreshold even at the upper endpoint. At a start the lower fresh weight exceeds the largest possible excess during the pause. The old mass never decreases, excluding a second start. The renewal map is nondecreasing. At both ends of each excess interval the certified first full times agree. Induction therefore fixes all 5,999 completion labels within each schedule separately. This calculation allows correlated deviations. It gives no guarantee for per-pulse errors that can accumulate, changed gains, timing errors or unspecified initial states.
* [All 6,000 blocks as CSV](evidence/completions_9.csv) and [generator](numerics/timing_table.py). Block zero is silent. The time origin is immediately before the first source row. Corrected labels count source updates beginning at one. Raw labels add 100 to B and zero to A. Each raw pair occurs on two rows pointing to each other. Filter the A rows for nonempty partner fields to count each pair once. Both plans use the same H12 receiver. The H13 columns report completion on the schedule prepared from H13 permissions.
* [Time check](numerics/arrival_check.py) and [output](evidence/arrival_check_9.log). At fixed offsets a corrected half-window $h$ and relative timing error bounded by $b$ exclude A–B coincidences when $h+b<4$ in ticks. Equality is a sharp boundary for an inclusive gate with no timing error. For H12 the first equal raw index at +100 is 213, from blocks A37 and B19. With the known offset removed there are no equal indices. These are counts of model indices without a herald.
* [Integer arc check](numerics/net_independent.py) and [output](evidence/net_independent_9.log) independently verify all six covering lengths of §8.11. Multiplication by $(-31+3i\sqrt7)/32$ is isometric. Rounding both coefficients down on a grid of spacing $2^{-128}$ incurs an error below $3\cdot2^{-128}$ per step. The accumulated bound covers the sign and squared chord comparisons. At $K=1995$ and $20000$ the interval bounds are 53,678,964,230 and 1,138,132,207,758. They are upper bounds from short arc certificates. No run of that length was simulated.
* [Table I and noise](numerics/experiment_check.py) and [output](evidence/experiment_check_9.log). For the two runs we separate the printed counts from the separately rounded probabilities. Only the spacelike estimate of Eq. (3) is used. Its quoted uncertainty differs from a diagnostic calculation assuming independent errors. No background subtraction is made.

## 3. Full-text review decisions

The two reports from Claude cover [946e9cbb](https://github.com/antaris82/CNNA-Research/commit/946e9cbb02344c7c470410e8496bf21cf807b9c5). The new text and the extensions from Dot and OpenAI need fresh independent review.

| Review topic | Manuscript change and source |
|---|---|
| 1. Accidentals | §9.4 gives the numerical comparison of Table I with Eq. (3) of [Guerreiro et al.](https://arxiv.org/pdf/1204.1712), with explicit limits on interpretation. |
| 2. Locality | §9.1 attributes the inference to the authors of that paper, who defer the Bell comparison. |
| 3. Metastable elements | The comparison following §10.1 reconstructs the equal-share pulse example of [Universal quantum physics](https://arnold-neumaier.at/ms/univQP.pdf), §7.2, pp. 23–24. The single-element probability already assumes linearity. |
| 4. H10 | [Entropy §4.3](https://www.mdpi.com/1099-4300/28/11/1265) explicitly describes metastable elements after MI2. The readiness and persistence proofs give no lifetime or fluctuation mechanism. Electronic thresholding and an interval of zero mean event rate are distinct. |
| 5. MI2 | §11.1 now separates the reduced process of the MI1 instrument with DRP rates from the experiment-specific joint law of three detection channels. |
| 6. MI1 | §10.1 states the field-integral requirement and the missing local equilibrium. See also [Stör, post 17](https://www.astronews.com/community/threads/a-qft-based-quantum-universe-without-many-worlds.12619/post-157188). |
| 7. Theorem 1 | The discussion after §10.1 distinguishes the Neumaier–Westra precursor and Busch's dual reconstruction as described in Entropy §4.4. |
| 8. Proof status | §11.2 lists the principal earlier and new Lean results. The supplemental check also includes the local calibration branch, especially [threshold_rigidity](../register_complexity/temporal/limits/prototype/local/Rigidity.lean) and [register_rigidity](../register_complexity/temporal/limits/prototype/local/LocalApparatus.lean). |
| 9. Credits | §11.2 distinguishes Review 8, Claude's tracking proof and suggestions on repeated contact, pulse spacing, multi-output and late choice from the later work. |

## 4. Independent review requests

1. Rebuild with [these instructions](README.md#reproduce-from-a-checkout) and inspect the hypotheses of fast_optimal, hot_test_iff and fast_one_run. Verify that every original sample still consumes one update and that no activation consumes a negative amount of time. Test a cold arm with a nonzero common wait and a full admission at equality.
2. Check the clock with the 816 immediate completions removed **only from the extra waits**. A full record must still be written on each corresponding admission. Check the error assumption on cumulative input at silent ticks as well as at arrivals.
3. Recompute the signed relative delays before and after the flight correction. Reject any inference of laboratory simultaneity from these labels or any identification of a full projection with a physical click.
4. Keep two questions separate. Can a single physical interaction supply the nonlinear control and the cadence? Does an independently specified reduction of that instrument obey the DRP on a fixed operating domain? These statements remain open. No task, reservation, acceptance or review event is issued here.
