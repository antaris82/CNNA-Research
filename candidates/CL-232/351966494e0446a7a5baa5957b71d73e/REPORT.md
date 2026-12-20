## Statement and scope

CL-232, Paper H, Lean 4.35.0. Reservation `d000f3881f4f4e0ba5be3392ca3b7e76759fbb75`, parent `0ba1f17f56875a20c55770a29406e0f81a043784`. Verify explicit recurrent covers, rate ambiguity, the moving-root limit test, arbitrary single-star powers on monotone cofinal schedules, and the zero-history criterion. New: the zero-limit obstruction survives step errors that tend to zero in squared energy distance. Before taking a limit, there is a dyadic test excluding simultaneous proximity of two consecutive carried states to a proposed state with a sufficiently active row at sufficiently late visits to that row.

## Reuse and dependencies

The exact draft closure is pinned and ordered in `support.tsv`. `LocalStar.Rootless.Revisit.finite_upper`, `.late_crossing`, and `.native_rate_gap` certify late covers, their nonmonotone ordering, and the count gap (exactly n visits after 2n stages at either respective priority node; no limiting frequency is assumed). `Frontier.limit_test`, `.visits` and `.monotone_identity` check limits with roots that are missed, recur, or are eventually left by a monotone cofinal schedule. The last allows arbitrary finite powers of a single star per stage. `ReturnedHistory.recurrent_fixed`, `.lost_row`, `.iff_zero` and `.example_iff` treat carried states under the exact recurrence, including the actual explicit cover. The registered `p3cyHistoryBudget` controls projection loss along a finite history, not a simultaneous-nearness test at recurrent visits with step defects. The earlier exact recurrence endpoints do not supply that tolerance.

## Derivation and countercheck

At step n with selected root u, compare the proposed state y with the row flip of y through four links: y to X(n+1); X(n+1) to the true pulse of X(n); that pulse to the pulse of y; and the pulse of y to its row flip. The pulse is an isometry, so the third squared error is precisely that from X(n) to y. Applying the squared-distance estimate twice with a balanced split gives `visit_budget`: four bounds at dyadic precision k+4 imply row displacement at most epsilon(k). Arity growth controls the fourth link at the fixed input y; the assumed tracking bound controls the second link. If the row displacement exceeds epsilon(k), `late_exclusion` constructs arbitrarily late visits where the two successive states cannot both satisfy the tighter bound. No uniformity over candidate states is used.

A strongly convergent tracked history must thus be fixed by all recurrent row flips. `zero_limit` uses edge-coordinate extensionality, not a choice of a global threshold, when every root recurs. It does not claim that a noisy history with zero limit started at zero. The exact no-nonzero-start conclusion is a separate stock theorem using energy preservation. The rational surrogate controls verify the four-link bound, covering priority counts, and a nonzero-start example tending to zero under vanishing step errors. The surrogate does not certify Ω admission or an actual Ω trajectory.

## Primary sources

I. Halperin, *The Product of Projection Operators*, Acta Scientiarum Mathematicarum (Szeged) 23 (1962), 96–99, [original article](https://acta.bibl.u-szeged.hu/13958/1/math_023_fasc_001_002_096-099.pdf). Checked Theorem 1 and the discussion of the fixed finite product of orthogonal projections. There the powers converge strongly to the projection onto the intersection. Here the actual pulses are isometries, not dissipative projections: a common zero fixed space obstructs a nonzero strongly convergent carried history, rather than producing a relaxation law. Halperin's theorem is not a dependency.

## Implementation and build evidence

Run `bash /path/to/candidate/replay.txt` from the exact reservation worktree using Lean 4.35.0. The replay verifies draft hashes, builds registered dependencies, elaborates drafts and the isolated candidate, runs `leanchecker -v`, scans all constants in those modules in a temporary unregistered probe, and runs an exact rational control. `claim-gate.log` is the gate of the separate reservation, not the proof build.

Isolated build, kernel replay and exact controls exited 0 with zero warnings. Audited 1620 constants (30 in the new candidate module); every axiom list is a subset of [propext, Quot.sound]. The control ran 190,254 exact rational checks and 65 nonzero-start vanishing-defect stages.

## Result and remaining obligations

Candidate evidence for the exact CL-232 scope. No rate of convergence to a physical state, dissipation, autonomous schedule choice, or physical clock is implied. A possible convergent read on a smaller region is not the same as convergence of the carried vector. The actual history tracked is one pulse per visit, not the arbitrary single-star powers from the monotone cofinal operator comparison. No newly required child task was found. Independent verification and integration are outstanding.

## Integration and paper placement

Place within Paper H reactivation, VISITS.md and LIMIT.md. Reuse the pinned native closure in dependency order, checking any previous registrations for exact declaration identity. No active source, registry, exporter or catalogue row was changed by the candidate.
