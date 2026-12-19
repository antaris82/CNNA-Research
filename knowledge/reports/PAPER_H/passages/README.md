# Paper H · Does ordered construction start a clock?

[Paper H](../README.md) · [Prior transport results](../transport/README.md) · [Native replay and finite checks](joint/README.md)

## 1. Which order survives?

The orientation of each extension and the nesting of the admitted alphabets give two orders on the same Ω. A finite width changes a view. No child is removed from the ambient tree. To test the most direct execution rule we posit one response at each selected site and width step, respecting ancestry and layer precedence together. The construction of a sector alone has no operation instructing it to fire.

This test has a positive and a negative result. At finite support the final response is independent of every remaining admissible serialization. Even its signed outgoing row is unchanged when we add arbitrary descendant sites below that row. Yet every strong limit from sufficiently late, ordered single passages squares to identity on the fixed real carrier. Consequently they cannot supply a nontrivial continuous time group there. This closes the length gap of [the short-word estimate](../reactivation/WORDLIMIT.md) for this class. Even arbitrarily high powers in one block per site and layer only give diagonal weak limits. The latter statement is analytical.

One cannot start an enumeration of every site at the missing root. At fixed width a rooted descending sweep has a strong limit, but adding ever earlier ancestors can change a relative signal between zero and one. A global first tick, growth of the view and a clock measured in the resulting state are different claims.

## 2. Can the response determine its own waiting time?

There is a useful intermediate result between a supplied count and a compulsory evolution. At one site prepare a marked edge and retain its squared return at entry to each width. Advance by one label at the first positive turn whose fractional decrease reaches a specified response fraction. Both the comparison and the chronological update use the current state. One needs no input period, external repetition count or even-step rule. This still assumes a site, a preparation, a retained comparison, the choice of fraction and a first-crossing policy.

In [the relative test](RELATIVE.md), either the base sector deficit or the one-turn sibling fraction can supply the number. For sufficiently large starting width $q$ up to any fixed finite width ratio $L>1$, both rules first take one turn and subsequently select even counts of order $\sqrt p$ at width $p$. Their limiting squared returns are respectively $L^{-2}$ and $L^{-4}$. Reading $s=\log L$ makes the envelopes exponential. The initial sign change matters for restart. No strong contraction on the full energy carrier is inferred. Requiring the same amounts as **absolute** decreases exhausts the marked energy after a finite ratio. This dependence on the chosen comparison is a concrete test for proposed intrinsic execution laws.

## 3. What can disappear in a time average?

Two mechanisms have now been distinguished.

* On increasing single passages even an evolving preparation has a convergent squared read on every fixed edge at completed layers. Unresolved sign changes alone can leave positive variance. A persistent local variance is insufficient evidence of ongoing energy transport.
* On the separately prescribed alternating pair, a crest in the actual return record defines an averaging window. The previously found value $1/8$ at consecutive widths belongs to this experiment. Changing only the intermediate width between $q$ and $q+3$ yields either $1/18$ or $2/9$. The normalized trace on the moving active four-space retains $1/8$ under regrouping, with a different measurement functional. Exact matching of isolated angles ends after two links, including $2,3,9$.

No outcome selector, common Lorentz time, positive spacetime generator or semiclassical identification follows. The next discriminating experiment would use the same carried comparison at two adjacent active sites. The proof must account for the alteration of each site's incoming state by its neighbor, derive the interleaving and verify compatibility on overlapping views. Repeated switching between comparable blocks is precisely where the single-passage obstruction no longer applies.

## 4. Review and handoff

The six catalogue items below are open. All six Lean files are unsealed author drafts. The reuse search included the clock, scheduling, conflict and measurement tasks in the replayed inventory. The new claims concern ordered site and layer passages and full-star response, distinct from the separate CL-209 and CL-213 candidate work. No existing task is reassigned or closed.

| Item | Sources and exact review boundary |
|---|---|
| CL-247 | [Clock classification](ROOTLESS_CLOCK.md) · [RootlessClockDraft.lean](RootlessClockDraft.lean). Native impossibility of a forward natural timestamp on all nodes and signed label-cost laws. |
| CL-248 | [Order](GRID.md) · [Commutation](GRID_COMMUTE.md) · [Linear extensions](SWAPS.md) · [Sweep](SWEEP.md). [GridCommuteDraft.lean](GridCommuteDraft.lean) and [ScheduleSwapDraft.lean](ScheduleSwapDraft.lean) give native exchanges and finite successor-grid results. General jumps, tie witness and infinite sweep limits are analytical. |
| CL-249 | [Single site](ROW.md) · [Native bounds](ROWBUDGET.md) · [Whole carrier](TAIL.md). [RowBudgetDraft.lean](RowBudgetDraft.lean) and [GridTailDraft.lean](GridTailDraft.lean) use actual turns. The native lifting theorem requires a site decomposition. Its construction from arbitrary finite grids and the continuing-history consequences are analytical. |
| CL-250 | [Arbitrary powers and diagonal weak limits](DIAGONAL.md) · [Repeated blocks](REPEATS.md). Analytical extensions with fixed inputs, varying widths and externally controlled or calibrated repetition. |
| CL-251 | [Absolute loss](FEEDBACK.md) · [Relative loss at all steps](RELATIVE.md). Analytical first crossings for the evolving marked preparation at one site. Neither controller is derived from ancestry alone. |
| CL-252 | [WindowEnergyDraft.lean](WindowEnergyDraft.lean) · [Variance](WINDOW.md) · [Equal angles](BALANCE.md) · [First crest](SCALE.md) · [Processed trace](TRACE.md). Native finite and conditional moment results. Arithmetic classification, width dependence and spectral identification are analytical. |
