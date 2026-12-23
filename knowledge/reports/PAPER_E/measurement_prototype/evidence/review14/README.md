# Review 14 · Author verification

[Scope](../../REVIEW14.md) · [Proof guide](../../live14/README.md) · [Compiler](toolchain.log) · [Build order](build.log) · [Axiom probe](axioms.log) · [Kernel replay](kernel.log) · [Controls](control.log) · [Trace](trace.csv)

**Lean 4.35.0 without Mathlib.** The [extension replay](../../replay.py) built the 50 new modules in a fresh temporary directory with warnings as errors. Each passed leanchecker. The audit covered all 4,395 declarations in this import order including 341 theorem constants. Counts include generated constants. Only propext and Quot.sound appeared. The separate printed endpoint list covers 44 declarations. The 344 inherited proof modules are unchanged. Existing objects for the parent modules and earlier dependencies were reused. The script checked source inventories for 1,178 project files and 142 other imports. This is an author check of the extension. Both reviewers should use the [complete checkout procedure](../../README.md#reproduce-from-a-checkout).

## Finite calculation

From the study root, run

~~~sh
python3 -B live14/check_live.py
python3 -B live14/check_live.py --trace | sha256sum
python3 -B check_review14.py
~~~

[check_live.py](../../live14/check_live.py) advances the pilot with integer coordinates in powers of four. It uses the matched rotation recurrence on each complete emission and encloses the squared arm data at 96 and 192 binary fractional places. The emissions, finite lines, flight delays and the previous [H12 interval implementation](../../numerics/settled.py) run forward. The dose queues keep the input rank as an observation label. Only after both runs does the code read the [parent trace](../review13/trace.csv). The divided regime adds 24 startup ticks to the parent receiver times. The independent language implementation evaluates the reduced recurrences, not every Ω vector or theorem. The signed identities and norm conservation are checked in Lean. No laboratory event file is used.

For both runs $n=26081$, $K_s=67999$, $\kappa=2$, $(a_A,a_B)=(10,110)$. Suffix 5 denotes $m=5,E=7,g=2$ and suffix 1 denotes $m=1,E=0,g=100000$. These are normalized receiver gains $g=KP$. The integer upper bound 89950 in the log suffices for immediate saturation on the tested contacts. This is a finite arithmetic check distinct from the universal quantifier over sufficiently large integer **unnormalized** gains in Lean.

The CSV is sorted by rank. Row 2 denotes the early row, 3 the late row. Rank and raw slot start at zero. The first block has no full response and therefore no CSV row. Edge, injection, arrival and full are completed updates from one origin. For each row subtract the path length and the age at completion to recover the injection date. Subtract the corresponding delay to recover the edge. For example, rank 3 in the direct run has dates 18, 20, 30 and 30. The log also counts all early tags, including rank zero.

The first negative control rejects pilot gain 67998 at raw slot 5050 by exact arithmetic. The second runs a short prefix with $m=1,g=2$ at both precisions and finds an unfinished element in arm A at tick 31. This refutes the settling condition for that prefix. No subsequent count error is inferred from this test.

## Second recurrence check

[check_returns.py](../../live14/check_returns.py) uses a separate integer recurrence for the scaled pilot from the manuscript. It recovers the first worst slot, the minimum integer gain and the gap counts without reading the CSV. For the arm weights it uses the double-angle recurrence for the displacement from one half, then computes the contact and subsequent local renewals of the crossing element directly. It compares all 5,999 rows including both sets of dates and counts the ordered B-to-A pairs. The latter calculation uses 85-decimal-digit arithmetic without certified rounding bounds. It tests agreement with the settled solution, not the general H12 evolution. [Output](returns.log).
