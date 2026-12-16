# CL-105: constructive finite label extraction from a certified positive budget

## Statement and scope

Paper E, E-W2/E-W5/E-W6/E-W8, EW-RG7. Native Lean 4.35.0; source commit
`ad6c2028bc22779aa6a3d9d3428828e6172fedde`; claim
`540ab5adea6240eba6ebeb6bc553617a`.

On an explicit finite list of labels, take supplied Cauchy representatives
`CSeq QStar` of the weights and a rational lower bound $B>0$ on their
total. There is a bounded rational scan returning a label with positively
separated weight. If labels are duplicate-free and products of weights at
distinct labels are zero, the returned label is the unique positive one,
its weight is the entire total, and every other weight is zero. In
particular, a normalized ledger has exactly one weight equal to one. The
positive-selection proof does not need nonnegativity of each weight.
`c105ActualSingleton` instantiates this on the actual finite CL-103
Response ledger, on its full `Child.enum`, given corresponding sequences and
the stated budget and pairwise-zero certificates.

A separate conditional decoder for an actual CL-103 singleton column is
correct at arity $p\ge3$ for any rational read table with uniform certified
error $e < (p-2)/(2p)$. At $p=2$ two distinct columns have the very same
weight table; the threshold scan cannot distinguish them even at zero
error. The strict radius at $p\ge3$ is sharp for this half-threshold
decoder, not asserted optimal across all decoders.

## Reuse and dependencies

All candidate endpoints are in `LocalStar.Rootless`. `C105Scan.lean`
takes the Prop-only and rational scan core from the existing unsealed
`knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-RG-PH-CLOSURE/PositiveBudgetDraft.lean`,
with the current `ite_eq_left/right` lemmas and an added converse to
`ff_ew_first_above_none`. Draft SHA-256: `5ed8986a4cb1bb861f517b148c97ba8d165f61fa4db0c5efb0e06c4482afec6a`. It was not an active production import.
The constructive real API is `TreeR.lt_cotrans`,
`TreeR.eq_zero_of_mul_eq_zero_of_apart`, `TreeR.approxAt_close` and
`epsIndex`/`eps_pos`; the finite-list API is
`SComplex.sumRL`, `sumRL_le`, `sumRL_sub_carrier`, `sumRL_congr`,
`Word.depth` and `Child.enum`/`Child.nodup_enum`.
`C105Budget` adds the computed precision and the Type-valued witness, not
another real number implementation.

`C105Deficit` uses production `r249Amplitude`, `p3cw_eta_root_pair`,
`r249_amp_selected` and the sibling-column read. `C105Deficit` and
`C105Ledger` import the exact checked `C103Ledger` from immutable
`candidates/CL-103/f9f551556c074550971b4c2fa14e514d`, where
`c103Weight` is the weighted square of the actual pairing against
`ffMCSibV`. This is a candidate dependency, not an assertion that CL-103
is integrated. The CL-99–109 catalogue and the named RG drafts already
identify the Prop/Type distinction and the CL-101 comparison; no duplicate
registered theorem supplies this bounded Type witness and actual column
decoder.

## Derivation and countercheck

For $N=|L|$, compute a dyadic error $\varepsilon$ using the native
`epsIndex` below $B/(3N+1)$; thus $3N\varepsilon<B$.
If all rational readings satisfy $q_i\le2\varepsilon$, each actual weight
is at most $3\varepsilon$, contradicting the certified lower bound on
the total. If the scan finds $q_j>2\varepsilon$, it certifies
$w_j>\varepsilon>0$. Its result is a Type-valued subtype obtained by
matching the computation's `Option` and eliminating only the impossible
empty branch. With pairwise products zero, native apartness cancellation
forces $w_i=0$ for $i\ne j$; the singleton sum identity gives
$w_j=\sum_i w_i$. Separately, cotransitivity gives Prop-level existence
from strict positivity of the total without a supplied rational bound.

The actual column $j$ has weight $(p-1)/p$ at $j$ and
$1/(p(p-1))$ at each other label. Its selected weight is exactly
$1/2+\delta_p$, with $\delta_p=1/2-1/p=(p-2)/(2p)$; all other
weights are at most $1/2-\delta_p$. With $e<\delta_p$ the strict
$1/2$ scan returns $j$. At $e=\delta_p$, rounding just the
selected weight down to $1/2$ is already a certified failure.
The distinct binary labels `p3daBinaryChild` and `cnnaBinaryOne`
both give $(1/2,1/2)$. The deficit/predominant-label result never treats
the smaller positive entries as zero.

Independent `fractions.Fraction` calculations check 4,800 positive-budget
scans with perturbed approximants, and 8,255 exact actual-column formula
cases at $p=2,\ldots,128$, including the exact failure boundary.
These are mathematical controls, not proofs or a production replay.

## Primary sources

- Errett Bishop and Douglas Bridges, *Constructive Analysis* (1985),
  [Springer DOI 10.1007/978-3-642-61667-9](https://link.springer.com/book/10.1007/978-3-642-61667-9).
  Publisher record checked. Context for explicit error bounds over
  constructive reals, not a source for the specific Response construction.
- Douglas Bridges and Fred Richman, *Varieties of Constructive Mathematics*
  (1987), [Cambridge DOI 10.1017/CBO9780511565663](https://doi.org/10.1017/CBO9780511565663),
  [publisher excerpt, p. 4](https://assets.cambridge.org/97805213/18020/excerpt/9780521318020_excerpt.pdf#page=4).
  Checked the limited omniscience discussion and the distinction between
  ordinary decisions and constructive zero/apartness decisions. The new
  proof does not use a zero test or invoke LPO. No literature priority claim.

## Implementation and build evidence

From a detached checkout of the exact source SHA above, with Lean 4.35.0
(commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), run
`bash replay.txt <candidate-directory> <source-checkout>` (the script
writes logs into the supplied candidate directory; use a scratch copy for
replaying the sealed dossier). The script hashes all 10 CL-103 manifest
files, builds seven registered native dependency targets (1,108 jobs), then
compiles three CL-103 modules and four new modules into a fresh isolated
temporary output directory. New modules: `C105Scan`, `C105Budget`,
`C105Deficit`, `C105Ledger`. All exit 0. `Check.lean` audits all 53
declared endpoints: no axioms outside `propext`, `Quot.sound`. No
Mathlib, `Classical.choice`, proof escapes, or new build warnings in the
candidate. Build status and complete diagnostic lines are in `dependencies.log`, `build.log`, `axioms.log`.
No full production build, `lake check`, nor independent review claimed.

## Result and remaining obligations

The recorded conditional CL-105 proof obligation is implemented and passes
the isolated kernel build. No new linked obligation was found: CL-101
already covers the logically separate question of deciding exact support
when the guarantee is missing. In the actual ledger the representative
sequences, positive lower budget, and disjointness are inputs; the
algorithm neither decides arbitrary real equality nor derives exclusive
records from the dynamics. The deficit decoder only identifies the index
of a promised column from its weights. Independent review, then integration
with CL-103 (or its verified production equivalents), remain outstanding.

## Integration and paper placement

Register only after independent verification. Place scan/budget lemmas by
the native finite real-weight conversions, and keep the Response-ledger
bridges downstream of the accepted CL-103 equivalents. Bind the Paper E
computable-decoding claim to the exact hypotheses; keep it separate from
the CL-101 logical calibration and any dynamical occurrence or counting
law. No production module or canonical catalogue entry changed here.
