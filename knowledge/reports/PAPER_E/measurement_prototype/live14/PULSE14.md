# The live source, withdrawal and its exact domain

All theorem names below are in `CNNA.PaperELive`. The stem `Pulse14` applies to every source module in the table. The other three columns distinguish the construction from its comparison with older results.

| File suffix | Object | Principal Lean results | Domain |
|---|---|---|---|
| Read | Reference tap on the original divided circuit | release, silent, active | Finite monitor, sufficient gain |
| Rank | Times and signed pairs on this tap | launch_clock, support_clock, exact_source | Ideal input, monitor history certified by the earlier finite gain theorem |
| Drain | Removal of both output components | withdrawn, withdrawal_balance, isolated_bank, isolated_inlet | Arbitrary completed source vector |
| Step | One interaction compared with the earlier source | one_debit | Matched monitor, bank and inlet, dark output head and binary action when live |
| Match | Iterated source | agree_slot, agreement, debit_balance | All slot times after finite initialization, sufficient gain |
| Ledger | Sum of source and released energies | source_total | Same |
| Cost | Additional pilot and monitor terms | control_total, full_source_total | Control for every gain, full identity at sufficient gain |
| Dark | Full source output history and pilot | no_copy, same_monitor, live_monitor | Every gain and time |
| Loss | Fractional response | actual_defect, partial_iff | Loaded contact, strict interior level for the equivalence |
| Turns | Actual state at each circuit return | loop_turn, level_at, necessary | Before exhaustion for the lamp formula |
| Sharp | Exact domain of local source balance | driven_prefix, debit_iff_gain, finite_only | Positive gain and nonzero source capacity |

## State transition

The initialized six-arm bank has the earlier tuned amplitude. Each of its $n$ incoming slots carries the same signed pair $-q$. A separate pilot starts at $(1,0)$ and carries $n$ ready elements. The source occupies one slot of a shift circuit of length $m=1+\mathrm{extra}(b)$. These finite supplies and the divider are apparatus parameters. The step has no table of future emission dates or rotated pairs.

At the returning slot let $x$ denote the six-arm vector, $U$ its existing step and $d$ the newest pilot lamp level when a ready element is available. The working vector after the old switch is $y=dUx+(1-d)x$. If exhausted, the working vector is unchanged. Let $J$ insert the two coordinates into the orthonormal outgoing modes of age zero. The live transition is

$$
       v=J^*y,\qquad x'=y-Jv .
$$

Here `output` reads $v$ and `debit` retains $x'$. `drained` is the shift with this transition at its returning slot. The definition of `output` contains neither a test of a real number nor a second multiplication by $d$. `withdrawal_balance` proves $E(x')+\|v\|^2=E(y)$. The subtraction leaves the bank and inlet coordinates unchanged. The two modes are zero afterwards. Older tape coordinates are orthogonal to the withdrawal. By induction the source tape is zero at **all ages in every slot after each transition**, including when the pilot gain is insufficient. The pilot retains its own monitor records.

The archived circuit occurs only in proofs. Its tape head can be stale during a dark step. The reference `tap` gates that head by the new lamp while a ready element remains. Under the finite gain condition the lamp is binary. Paired source states agree on the monitor, bank and incoming coordinates, so the existing six-arm collision produces the same new pair in both. The dark step keeps the live tape empty. Thus `agreement` gives the same signed reference sequence for every slot time, including idle slots and the exhausted tail. No reference tape serves as the initial condition for propagation.

For the ideal input let $i_k$ be the raw pilot index recovered from the completed monitor at accepted rank $k$. With transitions numbered from zero the pair is available during transition $m i_k+(m-1)$ and is registered in the next state at time $m(i_k+1)$. `exact_source` and `agreement` give both directions of this support statement. The time difference equals $m(i_{k+1}-i_k)$, using the earlier four-or-five-step spacing result. The record serves to identify times after the run. The state transition does not query it.

## Sharp boundary for this switch

For a loaded contact the exact difference in quadratic weight is

$$
 E(x)-E(x')-\|v\|^2=d(1-d)E(x-Ux).
$$

For $0<d<1$ the step balances exactly if and only if $Ux=x$. This follows by cancellation and definiteness of the completed energy form. Neither a readout approximation nor an average enters this identity.

Write $K$ for **pilot** gain, $K_n$ for the previously computed finite minimum, and assume $K>0$ and $\mathrm{capacity}(q)\ne0$. Let `faithful` mean that the last-slot residual plus the actual released packet balances against the same returning input at every transition. Then

$$
 \mathrm{faithful}(q,n,b,K)\quad\Longleftrightarrow\quad K\ge K_n .
$$

The difficult implication uses no first failing real-valued comparison. Induct on the raw pilot prefix length. At each return the actual working state agrees in bank and inlet with the six-arm run at the current accepted rank. A full turn would therefore emit the rotated $q$ of nonzero capacity. Since the current tape is blank, the working state cannot be fixed by $U$. On a positive pilot stimulus, an undersaturated contact would have $0<d<1$, contradicting the assumed balance. On a nonpositive stimulus the lamp is zero. This proves the gain bound for the longer prefix and propagates the bank and inlet invariant. The converse follows from the binary simulation. For zero gain the switch can remain idle and balanced. The strict positivity assumption matters.

The earlier arbitrarily late small positive pilot stimuli now imply that for **each** fixed positive gain there is a length beyond which **no** divider restores exact local source balance for this particular switch. This conclusion concerns this output partition and this state-dependent interpolation. It leaves open a different switch with additional reservoir modes. It does not assert a violation of energy conservation in a laboratory, or derive physical photon events from the pilot.

`full_source_total` combines the source residual over all circuit slots, the accumulated output-pair norms and the separate pilot plus monitor energy. It is an exact quadratic identity on the certified regime. Pairing preservation between different initial preparations would require a separate theorem.
