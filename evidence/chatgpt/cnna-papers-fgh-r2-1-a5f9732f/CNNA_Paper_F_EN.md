# What does a register count?

**Response identity, relative phase and counting**

CNNA · Paper F · Jan Seeck (editor) · 29 December 2026 · R2.1 · [LaTeX source](CNNA_Paper_F_EN.tex)

**Abstract.** Can two histories have identical final records and disagree on the first write? They can, even for commuting writes on the same energy space. We give the least information about a prefix that suffices for every future label test. A binary response then supplies an example in which retaining a residue and restoring it before each contact give different count laws. In a second experiment an oriented beat and a decaying outlet give limiting shares $`7/10`$ and $`3/10`$. We derive an exact criterion for a majority to survive every allocation of the unobserved energy. The criterion requires neither a threshold nor the appearance of a unique physical event. We finally distinguish the sampling, energy and waiting-time assumptions needed to compare these results with a pair of detectors.

**Source key** · N registered native · D research draft · C isolated candidate · M Mathlib comparison. All Lean links use the same [source revision](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37).

## 1 Can one recover the first write?

Prepare two writable arms. Let $`W_A`$ and $`W_B`$ be their update maps. In the binary construction of the event-order study, $`W_BW_Ax=W_AW_Bx`$. Give a proposed decoder that common vector. If the decoder returns the arm written first in both runs, its answer must be both $`A`$ and $`B`$. Even a read of the entire final vector fails this test. The intermediate vectors still contain information. Retaining them changes the observation.

This example fixes what we mean by a history. A *read* is a specified function of a state. A *dose* is an additive nonnegative quantity on a specified list of outputs. A *mark* is a counter increment. A protected write survives a specified class of later operations. A *click* would require a detector and a time window. We use Paper E, §§1--3 and Appendix F, for these distinctions and the binary feeder. We keep the original contact indices even when an update produces no mark.

> **Lean F01** · N [`writer_commutes`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0245/CL214EventOrder.lean#L81) · N [`no_endpoint_first_label`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0245/CL214EventOrder.lean#L128) · N [`balanced_first_then_both`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0245/CL214EventOrder.lean#L135)

**Three observations of the same experiment**

With only the last vector we can ask which arms are occupied. With a time-ordered record we can ask which arm was occupied first. To predict the response to a new input we must also specify which continuations of a recorded history are admissible.

### 1.1 Which histories are interchangeable?

For a set of observations $`O`$, a set of labels $`K`$ and a relation $`o\models k`$, let

```math
S(u)=\{k\in K:\ \text{every letter of the finite word }u\text{ fits }k\}.
```

Then $`S(uv)=S(u)\cap S(v)`$. A conflict persists. If $`S(u)`$ is a singleton, its label persists under every *compatible* continuation. Pairwise compatibility is insufficient. On $`\{1,2,3\}`$ let observation $`i`$ exclude exactly label $`i`$. Each pair leaves one label and all three leave none.

> **Lean F02** · D [`compatible_app`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/JointTraceDraft.lean#L14) · D [`unique_persistent_if_compatible`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/JointTraceDraft.lean#L61) · D [`pairwise_compatible_not_joint`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/JointTraceDraft.lean#L83)

For time-dependent tests take arbitrary predicates $`L_k(u)`$. Define $`\mathcal R_u(k,v)=L_k(uv)`$ for every finite continuation $`v`$, including the empty word. For each fixed label this is the Nerode right congruence of its language [nerode]. Comparing every label at once takes the intersection of those congruences. We impose no finite-index condition.

**Theorem 1 · The information needed for a continuation**

Equality of $`\mathcal R_u`$ is the coarsest equivalence preserving current labels and respected by adjoining a letter on the right. It gives a well-defined update $`[u]\mapsto[uo]`$ and a read $`[u]\mapsto L_k(u)`$.

**Proof.** 
Evaluate at the empty continuation to recover the read. Substitute $`ov`$ for $`v`$ to recover the update. Conversely any such equivalence carries equivalent inputs through each letter of $`v`$. Induction followed by the current read gives equality of the two residual predicates.
∎

For instance, let one label recognize the complete pair $`ab`$ or $`ba`$ and a second recognize $`cd`$ or $`dc`$. The empty word and $`a`$ fail both current tests. Appending $`b`$ separates them. Thus the current set of labels alone works in the intersection model and can fail for a two-letter test.

> **Lean F03** · D [`residual_extend`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/GrandAttack/ResidualTraceDraft.lean#L13) · D [`read_mk`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/GrandAttack/ResidualTraceDraft.lean#L29) · D [`advance_mk`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/GrandAttack/ResidualTraceDraft.lean#L34) · D [`residual_coarsest`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/GrandAttack/ResidualTraceDraft.lean#L37) · D [`same_current_different_future`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/GrandAttack/ResidualTraceDraft.lean#L63)

### 1.2 Even the complete autocorrelation can miss a read

Write $`\mathrm A_j(x)=\sum_{k\ge0}x_k x_{k+j}`$ for a real train continued by zeros. Two trains with the same autocorrelation are called homometric. In phase retrieval, overall sign, translation and reversal are familiar ambiguities [phase,alphabet]. Here the lag is aperiodic. We separately test even the cyclic relabellings of the finite record. This quadratic lag differs from the ordered arm-label statistic of §7. Consider the following twelve-pulse trains in chronological order.

```math
\begin{aligned}
 x&=(1,-1,-1,-1,1,1,1,-1,1,1,-1,1),\\
 y&=(1,-1,-1,1,1,-1,-1,-1,-1,1,-1,1).
\end{aligned}
```

Every slot energy is one. Multiplying each train polynomial by its reciprocal Laurent polynomial gives identical coefficients. These are precisely the lags. None of the twelve cyclic shifts of $`x`$ or its reversal, with either overall sign, gives $`y`$. This last check is necessary. A shorter nine-pulse witness passes the sign and reversal test but admits a signed cyclic shift.

In the actual mixed step the train pairing agrees with the zero-padded lag. Prepare the train first. After five iterations of the mixed step at the prescribed binary site with parameter one, the fixed signed reads are $`157/256`$ and $`-227/256`$. Their squared values differ by $`105/256`$. Thus the full lag function together with all slot energies cannot predict this fixed output energy on every train.

> **Lean F04** · N [`ff_drp_lag_all_train`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPHomometric.lean#L119) · N [`ff_drp_lag_all_invariant`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPHomometric.lean#L97) · N [`cl70_nine_signed_cyclic_positive_control`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPNontrivialHomometry.lean#L63) · N [`cl70_twelve_not_cyclic_up_to_sign_or_reversal`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPNontrivialHomometry.lean#L34) · N [`cl70_slot_energies_twelve`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPNontrivialHomometry.lean#L53) · N [`cl70_actual_all_lags_12`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPNontrivialHomometry.lean#L265) · N [`cl70_read_twelve_exact`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPNontrivialHomometry.lean#L392) · N [`cl70_actual_energy_gap_twelve`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPNontrivialHomometry.lean#L443) · N [`cl70_no_lag_and_slot_energy_predictor`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPNontrivialHomometry.lean#L449)

## 2 An oriented binary experiment

Write $`B`$ for the real energy pairing on the named completion at a fixed pin, and $`E(x)=B(x,x)`$. As in Paper A, §§4--8, the pin fixes coordinates on a rootless tree. A chosen adjacent pair of sector reflections has a two-dimensional active plane. In its binary chart the oriented step sends $`(1,0)`$ to $`(-3/4,\sqrt7/4)`$. The symbols $`x+iy`$ below are shorthand for ordered real coordinates with the ordinary rotation law. This requires no choice of a complex structure on the entire completion.

Use the binary feeder of D1, §9.4. Label its two cuts $`A`$ (false) and $`B`$ (true). The protected doses on a unit input $`(x,y)`$ are

```math
w_A=\tfrac12(x+y)^2,\quad w_B=\tfrac12(x-y)^2,\qquad
 w_A-w_B=2xy,\quad w_A+w_B=1 .
```

Paper E, §2, assigns the coordinate squares $`x_E^2/2,y_E^2/2`$ to its two ports. The change of input

```math
(x_E,y_E)=(x+y,y-x),\qquad (x_E^2+y_E^2)/2=1
```

takes $`(1,0)`$ to the benchmark $`(1,-1)`$. It is multiplication by $`1-i`$ in the chart, hence commutes with the rotation. The doses agree at every index. Before squaring, $`y_E=-(x-y)`$ reverses the second signed channel. Substituting $`(1,0)`$ unchanged into E would give $`(1/2,0)`$ in place of $`(1/2,1/2)`$. The marker, writer and threshold rule in E (H2--H6) still require their own specifications. The calculation identifies neither feeder states nor signed readouts.

A switch of the two labels reverses the signed contrast. With $`z=(-3+i\sqrt7)/4`$ write $`z^j=u_j+i\sqrt7\,v_j`$. Then $`u_0=1`$, $`v_0=0`$ and

**(2.1)**

```math
\binom{u_{j+1}}{v_{j+1}}
 =\tfrac14\begin{pmatrix}-3&-7\\1&-3\end{pmatrix}
 \binom{u_j}{v_j},\qquad w_A(j)=\tfrac12+\sqrt7\,u_jv_j .
```

This is an exact rational recurrence, with $`u_j^2+7v_j^2=1`$. The cut evaluates the register of the prescribed preparation at phase $`j`$. Identification with successive preparations in a single apparatus needs the transport and wiring assumptions in E.

> **Lean F05** · N [`phase_actual_read`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L297) · N [`phase_unit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L289) · N [`binary_register_counterWeight`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L551) · N [`weights_bounds`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L567) · D [`actualRegisterImbalance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/PhaseFluxDraft.lean#L54)

The source feeder gives a further check. At a binary lateral site its two axis-fed protected energies are both apart from zero at each finite iterate. A unique mark in the next section therefore cannot mean that exactly one of these two input energies was nonzero. The storage position and the adjacent rotation exponent are distinct indices.

> **Lean F06** · N [`c109_feeder_register_energies`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/C109Feeder.lean#L188) · N [`c109_axis_fed_records_both_lit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0212/C109Trace.lean#L186)

### 2.1 A boundary identity for partial sums

Let $`S_A(n)=\sum_{j<n}w_A(j)`$ and $`S_B(n)=n-S_A(n)`$. For $`n\ge1`$,

**(2.2)**

```math
S_A(n)=\frac n2+2\sqrt7\,v_{n-1}v_n .
```

Indeed $`v_{j+1}-v_{j-1}=u_j/2`$ for $`j\ge1`$. Multiplication by $`2v_j`$ telescopes the products. The term $`j=0`$ vanishes. In particular $`|S_A(n)-n/2|\le 2/\sqrt7`$, independently of the train length.

No $`v_j`$ with $`j>0`$ vanishes. A short arithmetic proof uses $`t_j=2\operatorname{Re}(z^j)`$, so $`t_0=2`$, $`t_1=-3/2`$, and $`t_{j+1}=(-3/2)t_j-t_{j-1}`$. The numerator $`2^jt_j`$ stays odd for $`j\ge1`$ by the recurrence. If $`v_j=0`$, then $`t_j=\pm2`$. Thus $`S_A(n)`$ and $`S_B(n)`$ are irrational for $`n\ge2`$. The parity argument is an alternative proof. The Lean proof uses the adjacent-word obstruction and the prefix coefficient.

> **Lean F07** · N [`prefix_second`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L34) · N [`second_ne`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L86) · N [`prefix_irrational`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L108) · N [`no_threshold`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L118) · N [`prefix_first`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L363)

## 3 One update, two reservoir conventions

A local register retains $`r_j\in[0,1)`$, adds $`w_j\in[0,1]`$ and pays one unit whenever the sum reaches one. Thus

```math
d_j=\mathbf1_{\{r_j+w_j\ge1\}},\qquad
 r_{j+1}=r_j+w_j-d_j,\qquad
 N(n)+r_n=r_0+\sum_{j<n}w_j .
```

Here $`N(n)=\sum_{j<n}d_j`$. The last identity follows by summation. The update is specified. In the rational quadratic extension used here the comparison is decidable. We do not assume such a decision for an arbitrary real name.

For a larger nonnegative rational dose $`x`$ a finite drain needs enough iterations. With integer fuel $`f\ge x`$ the quotient and remainder satisfy $`x=n+r`$, $`0\le r<1`$. Summing the ledger for nonnegative inputs and a valid initial residue puts the total count within one unit of the total dose. Extending the half-open specification to every named real $`x\in[0,1]`$ is equivalent, at the level of existence propositions, to LPO. The obstruction already occurs at the upper endpoint. An exact quotient distinguishes $`x=1`$ from $`x<1`$ and can thus test one minus the native real encoding a first hit. Conversely LPO supplies the comparison. This result gives no total executable counter for real names.

> **Lean F08** · N [`ff_drp_unit_drain_spec`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0183/GenesisDRPCountBridge.lean#L20) · N [`ff_drp_count_train_balance`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0183/GenesisDRPCountBridge.lean#L69) · N [`ff_drp_count_train_bracket`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0183/GenesisDRPCountBridge.lean#L92) · N [`ffDRPExactRealUnitDrain`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0183/GenesisDRPExactRealDrain.lean#L15) · N [`ff_drp_exact_real_unit_drain_iff_lpo`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0183/GenesisDRPExactRealDrain.lean#L95)

**Theorem 2 · Retained residues**

Let $`a,b\in\mathbb Q\cap[0,1)`$ be the two seeds. For each $`n\ge2`$,

```math
r_A(n)+r_B(n)=1\quad\Longleftrightarrow\quad a+b\in\{0,1\}.
```

With $`a=b=0`$ the first update is silent and each later update pays exactly one unit across the two arms. For $`a+b=1`$, $`0<a<1`$, $`a\ne1/2`$, each update pays exactly one. Each retained register has limiting rate $`1/2`$.

**Proof.** 
The sum of residues is congruent to $`a+b`$ modulo one. By (2.2) both residues are strictly between zero and one for $`n\ge2`$. Their only possible integral sum is one. At the first update each input is $`1/2`$. Empty registers end that step at $`(1/2,1/2)`$ and complementary seeds off the midpoint retain a sum of one. Subtract the joint balances at two successive times. The rate follows from (2.2) and $`|N(n)-S(n)|<1`$.
∎

At $`(1/2,1/2)`$ both pay immediately and both are empty afterwards. The next update is silent. The equivalence concerns the sum at a given time. It does not characterize all prefixes with a single payment. The general rate statement is a deduction from the ledger. The directly indexed convergence theorem uses quarter seeds.

> **Lean F09** · N [`run_ledger`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L438) · N [`run_bounds`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBinaryPhaseCounter.lean#L606) · N [`complement_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedGap.lean#L140) · N [`zero_first`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L66) · N [`each_after_zero`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L145) · N [`total_after_zero`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/SeedInvariant.lean#L153) · D [`interior_carried_exclusive`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeCounterControlDraft.lean#L683) · D [`carried_pair_averages`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeCounterControlDraft.lean#L219)

### 3.1 A control with identical inputs

Restore the same seed before each addition. On arm $`A`$ the rule becomes $`d_j^{(a)}=\mathbf1_{\{w_A(j)\ge1-a\}}`$. The following comparison keeps the rotation, feeder and observation times fixed.

**Proposition 1 · Reset separates the rates**

For every $`m\ge0`$, among the first $`3m`$ inputs, seed $`7/8`$ pays at least $`2m`$ times and seed $`1/8`$ at most $`m`$ times.

**Proof.** 
Put $`Y_j=2w_A(j)-1=\operatorname{Im}(z^{2j})`$. For two indices a distance $`k=1`$ or $`2`$ apart, $`|Y_j+Y_{j+k}|\le2|\operatorname{Re}(z^k)|`$, equal in bound to $`3/2`$ and $`1/4`$, respectively. Two strict values below $`-3/4`$ are impossible in a triple. Two values at least $`3/4`$ would need equality at distance one. Equality at the threshold is impossible because $`w_A(j)`$ is $`1/2`$ plus a rational multiple of $`\sqrt7`$. Sum over disjoint triples.
∎

For complementary noncolliding reset seeds, one payment still occurs at every update. The different rates therefore survive a test of exclusivity alone. An independent finite-grid construction permits arbitrary complementary inputs on a common mesh. There the initial residue lies on a fixed offset grid that avoids exact equality. Its mesh, offset and rule for propagating the carry are inputs.

> **Lean F10** · D [`reset_exclusive`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeCounterControlDraft.lean#L498) · D [`reset_prefix_separation`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeCounterControlDraft.lean#L614) · D [`variable_grid_trace`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/VariableGridDraft.lean#L26) · D [`residue_forgets_unit_carry`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/DiscreteResource/DiscreteResourceDraft.lean#L166) · D [`clock_and_carry_wrap`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/2026-12-16-EVENT-IDENTITY/NativeClock/NativeClockDraft.lean#L191)

**A reproducible six-contact check**

The first six carried labels from empty registers and the two reset words are shown below. A dot means that neither register pays. Each reset uses the complementary seed on $`B`$.

```math
\begin{array}{c|cccccc}
 j&0&1&2&3&4&5\\\hline
 \text{empty, then carry}&\cdot&B&B&A&A&B\\
 \text{reset }a=7/8&A&B&A&A&A&B\\
 \text{reset }a=1/8&B&B&B&A&B&B
\end{array}
```

## 4 What does one phase read determine?

For two distinct marked siblings at width $`q`$, let $`P_0`$ denote the base sector projection and $`v_i,v_j`$ their evaluation directions. Write $`R_i,R_j`$ for the sibling reflections and $`R_0`$ for the base reflection. The list is in execution order from left to right. We apply the cut at $`i`$ first, then the cut at $`j`$, then the base cut. Thus $`U=R_0 R_j R_i`$, with the rightmost factor acting first. Set $`A_n=B(v_i,P_0U^ny)`$, $`B_n=B(v_j,P_0U^ny)`$. These signed amplitudes share the labels of the arms only in this experiment.

**Proposition 2 · A sharp dark interval**

Four successive zeros of either signed read force both reads to vanish from the first of those four times. For $`q>2`$ three consecutive zeros followed by a nonzero read are attainable.

**Proof.** 
The sum and difference modes have cosines $`c_+=1-2(q-2)/q^3`$ and $`c_-=1-2/q^2`$. The two plane recurrences give

```math
A_{n+2}+A_n=(c_++c_-)A_{n+1}+\frac4{q^3}B_{n+1}
```

and its partner with $`A,B`$ exchanged. If $`A_0,\dots,A_3`$ vanish then $`B_1=B_2=0`$. Its recurrence now gives $`B_0=B_3=0`$. Iterate. For sharpness one chooses the two quadratures of the two modes so that $`A_0=A_1=A_2=0`$ and $`B_0\ne0`$. At the middle time the constructed base projection vanishes. The recurrence gives $`B_2=-B_0`$ and $`A_3=-4B_0/q^3`$. The full-space realization requires the independent modes at $`q>2`$.
∎

At $`q=2`$ the formal collective multiplier is one. No second independent plane is assumed. The two quadratures of a calibrated mode close under the word, but the base cut can lose one. A positive detection threshold replaces zeros by intervals and needs a new estimate.

> **Lean F11** · D [`ff_fixed_phase_actual_orbit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/FixedPhaseReadDraft.lean#L157) · D [`ff_fixed_phase_actual_base_only_failure`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/FixedPhaseReadDraft.lean#L253) · N [`p3psWord`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0152/PrimitiveWordEval.lean#L10) · D [`ff_phase_marked_recurrence`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativePhaseDurationDraft.lean#L188) · D [`ff_phase_actual_four_dark`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativePhaseDurationDraft.lean#L249) · D [`ff_phase_three_dark_attained`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativePhaseSharpDraft.lean#L175) · D [`ffPhasePairWord`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativePhaseDurationDraft.lean#L22)

### 4.1 The cost of an unknown reference

Use the two orthogonal calibrated mode charts $`X(z),Y(w)`$ of the sibling construction with independent unit coordinates $`z,w`$. The desired effect is

```math
f(z,w)=\tfrac12\bigl(1+\operatorname{Im}((z\overline w)^2)\bigr).
```

A single read $`Q`$ obeying the parallelogram identity on the ambient space has uniform approximation error at least $`1/2`$ on $`X(z)+Y(w)`$. Indeed $`f(z,-w)=f(z,w)`$. Averaging the two signs of the second input leaves $`Q(X(z))+Q(Y(w))`$ with the same error bound. On phases $`z=e^{i\pi/4},e^{-i\pi/4}`$ and $`w=1,i`$ the target is the diagonal matrix with entries one and off-diagonal entries zero. The alternating sum of the four approximations vanishes, whereas the target sum is two. Thus $`4e\ge2`$. The two chart energies have constant positive sum for the nondegenerate pair, so an energy multiple realizes the constant $`1/2`$. For a fixed known $`w`$ a calibrated quadratic read instead recovers $`f`$ exactly. The quantifiers $`\exists Q\,\forall w`$ and $`\forall w\,\exists Q_w`$ distinguish these experiments.

> **Lean F12** · D [`calibrated_orbit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeSiblingWordDraft.lean#L384) · D [`uniform_error_lower`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeSiblingReadBoundaryDraft.lean#L174) · D [`sharp_uniform_error`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeSiblingReadBoundaryDraft.lean#L235) · D [`fixed_reference_exact`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeFixedReferenceDraft.lean#L61)

## 5 A majority that survives the unseen tail

The bank is the internal pair of real amplitudes retained from one contact to the next. Prepare it with unit phase $`x`$, a unit step $`z`$ and survival fraction $`0<R<1`$. With an empty inlet stream and an initially blank output store the fresh mass at $`j`$ is $`(1-R)R^j`$. The plus fraction of that mass is $`f(z^jx,1)`$, the minus fraction is its complement. In the reversible sequence model a stored pulse of age zero moves by one slot without changing its value. This accounts for each fresh contribution exactly once. Let $`L_N,D_N`$ denote the two cumulative energies. Then

**(5.1–5.2)**

```math
\begin{aligned}
 L_N+D_N&=1-R^N,\\
 L_N-D_N&=\operatorname{Im}(x^2M_N),&
 M_N&=(1-R)\sum_{j<N}(Rz^2)^j .
\end{aligned}
```

The sequence model has a bank, an inlet stream and a stored stream. The calibrated sibling word supplies a relative phase. Their relation here is an identity of the named reads. Full identity of their carriers would require a further intertwining map.

> **Lean F13** · N [`step_back`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L121) · N [`back_step`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L129) · N [`protected_pulse`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L202) · N [`sampling`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288JointStep.lean#L251) · D [`no_stored_feedback`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeStoredInfluenceDraft.lean#L63)

**Theorem 3 · Diagonal limit and finite decision**

The cosines of §4 determine half-angles $`\phi_-,\phi_+\in[0,\pi/2]`$. For $`q\ge2`$ set

```math
\sin^2\phi_-=\frac1{q^2},\qquad
 \sin^2\phi_+=\frac{q-2}{q^3},\qquad
 z_q=\exp\bigl(4i(\phi_--\phi_+)\bigr).
```

Thus $`c_\pm=\cos(2\phi_\pm)`$. In the chosen orientation $`z_q`$ is the fourth power of the ratio of the two *half-angle* phases, equivalently the square of the ratio of the corresponding multipliers of $`U`$. Set $`\lambda_q=(q-1)/q^3`$, $`a_q=1-8\lambda_q(1-\lambda_q)`$ and $`R_q=a_q^2`$. Take $`x=1`$ and lengths $`N(q)`$ with $`N(q)/q^2\to\infty`$. Then

```math
(L_{N(q)},D_{N(q)},R_q^{N(q)})\longrightarrow (7/10,3/10,0).
```

For all sufficiently large $`q`$, every split of the remaining mass into nonnegative parts leaves the plus register strictly larger. The choice $`N(q)=q^3`$ suffices.

**Proof.** 
Rationalizing the difference gives $`q^2(\sin\phi_--\sin\phi_+)=2/(1+\sqrt{1-2/q})\to1`$. Since the derivative of $`\arcsin`$ at zero is one, $`q^2(\phi_--\phi_+)\to1`$. Hence $`q^2(z_q-1)\to4i`$. Since $`q^2(1-R_q)\to16`$, the scaled denominator $`q^2(1-R_qz_q^2)`$ tends to $`16-8i`$. The positive mass bound gives $`R_q^{N(q)}\to0`$, for instance by $`(1-t)^N\le1/(1+Nt)`$ for $`0\le t\le1`$. Thus

```math
M_{N(q)}=\frac{1-R_q}{1-R_qz_q^2}\bigl(1-(R_q z_q^2)^{N(q)}\bigr)
 \longrightarrow\frac{16}{16-8i}=\frac45+\frac25i .
```

Apply (5.2). For any recorded values $`l,d`$ and remainder $`s\ge0`$, plus wins under every split precisely when $`l>d+s`$. Necessity assigns all of $`s`$ to minus. This same extreme split proves sufficiency. Here the margin tends to $`2/5`$.
∎

The angle convention is testable. Using the fourth power of the *full* multipliers' ratio instead would give $`q^2(z_q-1)\to8i`$. The limiting moment would be $`16/(16-16i)=(1+i)/2`$ and the shares would be $`3/4,1/4`$. That is a different step.

The result reverses with conjugate phase. At $`z=x=1`$ both sides remain equal and positive from the first deposit. At fixed $`N`$, sending $`q`$ to infinity first leaves total output zero. These controls exclude a label determined by arity alone.

> **Lean F14** · N [`siblingPhase_scaled`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeSiblingBeat.lean#L350) · N [`scaled_denominator_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeBeatDenominator.lean#L61) · N [`diagonal_moment_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean#L273) · N [`cubic_long_window`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeOutletLimit.lean#L307) · N [`locked_iff_all_completions`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288TerminalTail.lean#L10) · N [`terminal_pair`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L97) · N [`cubic_terminal_decision`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L116) · N [`nonzero_balanced_no_lock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288OmegaTerminalDecision.lean#L145) · N [`contrastRoot_square`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeSiblingBeat.lean#L25) · N [`collectiveRoot_square`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeSiblingBeat.lean#L44) · N [`siblingPhase`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0261/CL288NativeSiblingBeat.lean#L23)

### 5.1 The same full preparation with two reference choices

The sibling calculation in Theorem 3 can be compared with a second route to the same numerical shares. At a six-arm site, two arms carry the internal coordinates, two bring in successive inputs and two store the outgoing amplitudes. Keep this site fixed. Use the adjacent rotor times the inverse current rotor. With the specified unit bank and quiet inlet the oriented moment again gives $`7/10,3/10`$ on the long window. The same preparation read with the single native rotor gives $`1/2,1/2`$. This is an actual comparison of output differences in the six-arm word. Equality of the two numerical pairs from the sibling and adjacent constructions is insufficient to identify their internal motions. Paper H, §7, treats the additional inlet term and the second compression.

> **Lean F15** · N [`beat_exact`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/AdjacentOmega.lean#L21) · N [`beat_scores`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/AdjacentOmega.lean#L24) · N [`same_preparation`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/AdjacentOmega.lean#L41) · N [`distinct`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/AdjacentOmega.lean#L53) · N [`named_window_error`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/AdjacentWindow.lean#L219) · N [`terminal_gap_survival`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0269/AdjacentWindow.lean#L271)

### 5.2 Two thresholds

Call a threshold reached when some finite prefix is at least that threshold. For nonnegative $`t,u`$, double hits are excluded for *all* unit preparations and unit steps exactly when $`t+u\ge1`$. Necessity when $`t+u<1`$ follows by freezing the phase, choosing the plus share strictly between $`t`$ and $`1-u`$, then waiting. Sufficiency follows from the strict finite total bound.

For the specified nondegenerate sibling step let $`v=(1-R)/(1-Rz^2)`$, understood natively as the solution of the moment equation. Put $`\ell=(1+\operatorname{Im}(x^2v))/2`$. Every finite prefix of each output lies strictly below its own limit. A single bin may be dark, but two neighboring bins give a positive contribution to each side. Consequently the thresholds $`t,1-t`$ are reached on the plus and minus sides precisely for $`t<\ell`$ and $`\ell<t`$, respectively. At equality neither is reached. Constructively, exactly one hit requires the exhibited strict separation $`t<\ell\lor\ell<t`$.

> **Lean F16** · D [`Reached`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeEventWindowDraft.lean#L109) · D [`no_double_iff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeSharpThresholdDraft.lean#L104) · D [`strict_prefix`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeThresholdLawDraft.lean#L103) · D [`complementary_threshold_law`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeThresholdLawDraft.lean#L122) · D [`one_iff_apart`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeThresholdLawDraft.lean#L141) · D [`at_tie`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeThresholdLawDraft.lean#L149) · D [`two_bin_bound`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeReturnBoundDraft.lean#L105)

## 6 The cost of seeing a phase

Let $`(c,s)`$ be a unit rotation. Along its orbit from $`(1,0)`$ put $`X_j=x_j^2-y_j^2`$, $`Y_j=2x_jy_j`$ and $`T_j=cX_j+sY_j`$. Direct multiplication gives $`T_j-T_{j+1}=2sY_j`$ and $`|T_j|\le1`$. For any real masses $`m_j`$,

**(6.1)**

```math
2s\sum_{j<N}m_jY_j=m_0T_0-m_NT_N+
 \sum_{j<N}(m_{j+1}-m_j)T_{j+1}.
```

The free endpoint $`m_N`$ cancels. No division at $`s=0`$ has been made. On an unweighted contiguous window with $`s\ne0`$, the absolute value of the sum of the deviations $`w_A-1/2`$ is at most $`1/(2|s|)`$. For positive total sampling mass a vanishing normalized bias follows if the endpoint and total variation bound divided by that mass tends to zero, at fixed nonzero $`s`$. This is an analytical consequence. Phase-dependent sampling need not meet it.

> **Lean F17** · D [`phaseBoundary_step`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/PhaseFluxDraft.lean#L24) · D [`phaseBoundary_pythagoras`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/PhaseFluxDraft.lean#L68) · D [`weightedPhaseFlux_telescope`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/PhaseFluxDraft.lean#L126) · D [`actualEnergyScheduleFactors`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/ReadScheduleDraft.lean#L44)

A related boundary calculation uses the trains $`(a,b,-a)`$ and $`(a,-b,-a)`$ with a fixed symmetric bilinear read. Their stationary quadratic contrast is $`A_{j+1}-A_j`$ for the scaled adjacent-orbit read $`A`$. If $`A_{k+N}-A_k`$ is uniformly bounded above in $`N`$, no positive lower bound on every contrast from $`k`$ onward is possible. Summation would force growth at least linear in $`N`$. The assumption is on the partial sums. It cannot be inferred merely from symmetry. The underlying profile P88 still awaits paper reassessment. We use this as a separate conditional check.

> **Lean F18** · N [`ff_drp_stationary_difference_is_boundary`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPStationaryContrast.lean#L135) · N [`ff_drp_stationary_sum_boundary`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPStationaryContrast.lean#L161) · N [`ff_drp_stationary_no_uniform_margin`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0186/GenesisDRPStationaryContrast.lean#L231)

A change of reference may be signed. Let the doubled adjacent step be $`a+i b`$ and $`V_j=(\operatorname{Im}((a+ib)^j))^2`$, where the square is taken after the imaginary part. The positive increments satisfy

```math
\sum_{j<2N}(V_{j+1}-V_j)_+\ \ge\ N a^2 b^4 .
```

The two-step bound in the finite-budget argument uses $`a>0`$, $`b^2>0`$. Hence a fixed positive multiple cannot be charged on every step to disjoint fresh outputs of a fixed finite-energy return. Reading an existing register again would change the budget. A complementary test concerns coherent subtraction. For the unit bank with survival $`a^2`$, the least squared norm of an edit cancelling the first $`N`$ monitored outputs is $`1-a^{2N}`$. The orthogonal projection onto the span of the pulled-back probes realizes the minimum, since every feasible edit has that same projection.

> **Lean F19** · D [`pair_bound`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/budget/FiniteReferenceBudgetDraft.lean#L136) · D [`positive_bound`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/budget/FiniteReferenceBudgetDraft.lean#L229) · D [`closed_return_no_payment`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/budget/FiniteReferenceBudgetDraft.lean#L280) · D [`minimum_bank_cancellation`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/moving/NativeFutureComplementDraft.lean#L221) · D [`cost_mass`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/moving/NativeCancellationTimeDraft.lean#L31)

### 6.1 Two contacts in a specified order

Use two legal, disjoint inlet and outlet pairs with a common bank. Start with zero bank amplitude and blank monitored outputs. Each contact takes a bank amplitude $`d`$ and an incoming amplitude $`x`$ to $`(ad-bx,bd+ax)`$, $`a^2+b^2=1`$, $`0<a<1`$. The order is $`A`$ then $`B`$. Supply inputs $`1,y`$ once and leave later inlets empty. The first pair is $`(a,ay-b^2)`$ and $`d_1=-b(a+y)`$. Subsequent pairs are $`b(a^2)^nd_1(1,a)`$ at round $`n+2`$. Both late amplitudes vanish together. In particular $`y=-a`$ ends the emission after one round, whereas $`y=+a`$ leaves a nonzero tail forever.

Let $`S_j=d_j^2`$ and $`D_n=\sum_{j=1}^n S_j`$. Summing the contact identity gives

```math
(1+a^2)D_n=(1-a^{4n})(a+y)^2,\quad
 E_A(n+1)=a^2+b^2D_n,\quad
 E_B(n+1)=1+y^2-S_{n+1}-E_A(n+1).
```

From round two, changing $`-a`$ to $`+a`$ strictly increases $`E_A`$ and decreases $`E_B`$ at equal input energy. By summation by parts the energy-weighted mean exit round is $`1+(a+y)^2/((1+a^2)(1+y^2))`$. For $`a=329/512`$ the change is from $`1`$ to about $`1.82734`$. This last conversion to a first moment uses geometric decay. It has no time unit.

> **Lean F20** · N [`fresh`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeO6Concurrent.lean#L163) · N [`no_one_sided_tail`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeO6Concurrent.lean#L246) · N [`phase_stop`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0250/CL160NativeO6Concurrent.lean#L212) · D [`budget`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeTwoPortBudgetDraft.lean#L70) · D [`tradeoff`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeTwoPortBudgetDraft.lean#L134) · D [`dwell_formula`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeTwoPortTimeDraft.lean#L55) · D [`time_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeTwoPortTimeDraft.lean#L67)

A two-quadrature preparation $`y=aC`$, $`t=aS`$, $`C^2+S^2=1`$, delays the second component by one round. The bank after the second round is $`-b[a^2(a+y)+t]`$. Silence from round three is equivalent to $`a^2(1+C)+S=0`$. Besides $`(-1,0)`$ this gives the circle point with $`S/(1+C)=-a^2`$. Whether a discrete orbit reaches either point is a separate arithmetic question. A dwell experiment also permits either of two chosen directions to collect a majority by serving it first for sufficiently many steps. An alternating protocol has an explicit potential remainder in its finite bias. These are different schedules on a prepared state.

> **Lean F21** · D [`circle`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeTwoPortTimeDraft.lean#L208) · D [`slope`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeTwoPortTimeDraft.lean#L266) · D [`rest_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeTwoPortTimeDraft.lean#L255) · D [`finite_dwell`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeDwellBudgetDraft.lean#L124) · D [`positive_other`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeDwellBudgetDraft.lean#L132) · D [`opposite_bias`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeAlternatingAccessDraft.lean#L62)

## 7 Which clock is counted?

In the empty-register experiment let $`d_A(k),d_B(k)`$ now start at the *second* addition. This removes precisely one silent update. Define

```math
C_\ell=\lim_{N\to\infty}N^{-1}\sum_{k<N}d_B(k)d_A(k+\ell).
```

This is an ordered, uncentred pair frequency. A lag is an index difference on the original train. Deleting additional blank positions would change it.

For the benchmark with zero initial credits and both prices one, §2 identifies every dose with that of Paper E R3. The common update rule then identifies every increment by induction, including the first silent one. We may therefore apply E, §6.4 and Proposition A.2, with $`\varphi=\arccos(3/4)`$ and $`\beta=\arccos((2\sqrt7-3)/4)`$, to obtain

```math
C_0=0,\qquad C_1=\frac{\pi-\varphi-\beta}{2\pi},\qquad
 C_2=\frac{7\varphi+\beta-\pi}{2\pi}.
```

The transfer uses equality of the ordered inputs, starting credits and update rule. Agreement of marginal rates would not suffice. The native angle characterizations use units of $`\pi`$.

> **Lean F22** · N [`pulse`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PhaseBalance.lean#L22) · N [`event`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagPulses.lean#L28) · N [`pulse_sum`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagPulses.lean#L33) · N [`canonical`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/CosUnique.lean#L76) · N [`unique_beta`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/CosUnique.lean#L136) · N [`theorem_eight`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagLimits.lean#L68) · N [`on_ideal`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/LagLimits.lean#L79) · N [`coincidence`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/TrainLag.lean#L88) · N [`limit_at_stations`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/TrainLag.lean#L121) · N [`corrected`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/OpticalMeter.lean#L75)

**An internal test independent of the second angle**

Adding the two nonzero frequencies eliminates $`\beta`$ and gives $`C_1+C_2=3\varphi/\pi`$. This checks the sign and the factor of two. It is an algebraic consequence of the lag formulas. The finite station identities apply with a matching trace and the prescribed correction of the origin.

### 7.1 An adjacent table and a failed transfer

**ISOLATED CANDIDATE · CL-331 · PARTIAL RESULT**

In H17 of Paper E a source and delay lines feed two serviced receivers. First consider the infinite *ideal register sequence*. Its ordered adjacent table, retaining the original emission rank, has limit

```math
\begin{array}{c|cc}
     &A&B\\ \hline
  A&1/2-C_1&C_1\\
  B&C_1&1/2-C_1
 \end{array}.
```

On the binary tail the two off-diagonal counts differ on each finite prefix by at most one, as seen by telescoping the change of the $`A`$ indicator. The two row means tend to $`1/2`$, and the $`BA`$ entry is exactly the first lag above. Rank zero is empty. Its inclusion changes a bounded pair average by at most a term of order $`1/N`$. The native table also keeps rows and columns for empty and double outcomes. They have zero limiting mass. For the finite apparatus the identification of the adjacent pair at original ranks $`k,k+1`$ requires the scheduled receiver, nonnegative gain parameter and at least $`k+3`$ available positions. These are separate finite-prefix statements. Extending the sequence of tests does not exhibit one infinite installation.

> **Lean F23** · C [`joint_mean`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17AdjacentMean.lean#L130) · C [`normalized`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17AdjacentMean.lean#L137) · C [`joint_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17AdjacentMean.lean#L142) · C [`installed_joint`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17SerialLaw.lean#L66) · C [`original_mean`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17OriginalTable.lean#L134) · C [`original_limit`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17OriginalTable.lean#L137) · C [`original_partition`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/H17OriginalTable.lean#L140)

Now count a write as funded only if the corresponding reserve debit is positive. In the two preparations of E R3, §5.3, the dynamics, ports, total energy, entire signed inlet and pilot (the timing signal) agree, and the monitored region starts blank. The full states differ. Energy from a donor mode coupled to the receiver is moved to an orthogonal spectator in one preparation. Write $`\gamma`$ for the coupling, with $`0<\gamma^2<1`$. Both first debits equal $`\gamma^2`$. At the second contact the debits are $`\gamma^2-\gamma^6>0`$ and $`-\gamma^6<0`$, although both second squared readings exceed the same threshold $`\alpha^2/2`$. Here $`\alpha>0`$ is the retention amplitude. The respective signed readings

```math
-\alpha(1+\gamma^2)-\gamma^4,\qquad -\alpha-\gamma^4
```

differ by $`-\alpha\gamma^2`$. Thus the funded pairs are $`(1,1)`$ and $`(1,0)`$. No function of the listed reduced data can decide even the second funded event. This argument does not test a decoder supplied with the full signed record. The frequency law for one specified complete loaded preparation remains open.

> **Lean F24** · C [`equal_energy`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedWitness.lean#L66) · C [`second_funding_differs`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedWitness.lean#L119) · C [`off_second_value`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedWitness.lean#L125) · C [`entire_same_feed`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L89) · C [`full_pilot`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L94) · C [`full_two_debits`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L119) · C [`full_second_record`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L134) · C [`actual_second`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedIdentifiability.lean#L55) · C [`no_reduced_funded_decoder`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedIdentifiability.lean#L68) · C [`original_two_rank_paid`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedTwoRanks.lean#L47) · C [`no_reduced_two_rank_law`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedTwoRanks.lean#L54) · C [`both_blank`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-331/c97581dd4820433ea631ffb93b2707d7/src/FundedOriginalRanks.lean#L106)

### 7.2 What the waiting-time theorem covers

Use the settled-contact recurrence and positive excess of Paper E R3, Appendix D.3. For $`g,\kappa\in\mathbb Q(\sqrt7)`$ with $`g\ge1`$ and $`\kappa>1`$, put $`\Lambda=1+2\kappa`$. With the calibrated starts, fix an arm and a contact type. The full-orbit mean $`x_m`$ of the waiting indicator satisfies $`A\le\Lambda^m x_m\le B`$ for some $`A,B>0`$ and all sufficiently large $`m`$. The number of blocks tends to infinity first. If the starting cell is already complete, its mathematical completion time is zero whereas the service convention H13 still holds a final tick. The waiting comparison here concerns $`m\ge1`$. A prescribed subsequence needs its own sampling result.

The general real-parameter parity estimate assumes a code *and a mean*. Supplying codes for every real $`\kappa>1`$ even at $`g=1`$ and one extra tick implies the limited principle of omniscience, the ability to decide whether an arbitrary binary stream ever takes the value one. This implication is a logical cost. The frequency estimate alone gives no uniform worst-case deadline for finite trains.

> **Lean F25** · N [`wait_codes`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualCode.lean#L221) · N [`contact_rate`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualWaitRate.lean#L117) · N [`full_orbit_rate`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3ActualWaitRate.lean#L146) · N [`conditional_real_mean_rate`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3RealGainBounds.lean#L172) · N [`actual_arbitrary_gain_codes_imply_lpo`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0271/D3CodeBoundary.lean#L191)

## 8 Can an intensity record serve as a clock?

For a pair $`x=(u,v)`$ form

```math
D(x)=u^2+v^2,\quad J(x)=u^2-v^2,\quad T(x)=2uv .
```

For a finite packet of rows use a subscript $`\Sigma`$ to denote a sum over rows. The exact timing identity is

```math
D_\Sigma^2=J_\Sigma^2+T_\Sigma^2+
     4\sum_{i<j}(u_i v_j-v_i u_j)^2 .
```

The cross terms in the expansion give the last sum. Thus the product of the two directional reads $`D_\Sigma\pm J_\Sigma`$ equals $`T_\Sigma^2`$ precisely when all rows are collinear. Even then the sign is invisible. At the specified binary site with parameter one the inputs $`(1,1)`$ and $`(1,-1)`$ have the same intensities on both arms at every slot and every step. Their signed rates are opposite and nonzero. The reversal affects only the second coordinate. Global negation leaves $`D,J,T`$ unchanged. No decoder of this intensity record works on both preparations.

> **Lean F26** · N [`two_cross`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketClock.lean#L23) · N [`packet_clock`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketClock.lean#L62) · N [`spread_nonneg`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketClock.lean#L70) · N [`aligned`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketTime.lean#L74) · N [`saturated`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketTime.lean#L96) · N [`polarity`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketTime.lean#L190) · N [`same_intensities`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketTime.lean#L206) · N [`no_rate_decoder`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/PacketTime.lean#L243)

### 8.1 Removing affine drift

A signed contrast allows a different question. Sample the prescribed two symmetric pairs of phases at $`k,k+1,k+3,k+4`$, using the matched register settings. Let the readings $`X_i`$ include a common offset and an error $`d t_i`$. Put $`w=t_4-t_1>0`$, $`t_3-t_2=\zeta w`$, $`0<\zeta<1`$. In

```math
(X_3-X_2)-\zeta(X_4-X_1)
```

the affine error vanishes. The two symmetric lag identities leave the central signed reading multiplied by a known nonzero factor proportional to $`1-\zeta/4`$. The common time origin and unit drop out. If a different ratio $`\zeta'`$ with $`0<\zeta'<1`$ is used both in subtraction and calibration, the residual at the true central read is $`(\zeta-\zeta')dw`$. Thus an erroneous ratio is invisible in a drift-free control. This deduction concerns the signed read and the specified phase offsets.

> **Lean F27** · N [`symmetric_lag`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockDrift.lean#L32) · N [`affine_unique`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockDrift.lean#L123) · N [`coefficient_pos`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatio.lean#L89) · N [`normalized_unique`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatio.lean#L96) · N [`sample_invariant`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatio.lean#L109) · N [`recalibration_residual`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatioBias.lean#L58) · N [`drift_free_recalibration`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PHASE_III/Phase3_0267/ClockRatioBias.lean#L99)

A two-way timing exchange has a different ambiguity. With outgoing and returning delays $`u,v\ge0`$ and offset $`\delta`$, the readings $`(u+\delta,v-\delta)`$ are invariant under

```math
(\delta,u,v)\mapsto(\delta+s,u-s,v+s),\qquad 0\le s\le u.
```

If $`u>0`$ there is no universal offset estimator from these two values. An admissible time-dependent shift preserves even the complete sequence of such exchanges. A common origin therefore needs more information than this pair.

> **Lean F28** · C [`shift_read`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-293/d331ec98cc8c4a0c909a282d6d1dd64f/EchoAmbiguity.lean#L23) · C [`shift_admissible`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-293/d331ec98cc8c4a0c909a282d6d1dd64f/EchoAmbiguity.lean#L29) · C [`no_estimator`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-293/d331ec98cc8c4a0c909a282d6d1dd64f/EchoAmbiguity.lean#L42) · C [`drift_indistinguishable`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-293/d331ec98cc8c4a0c909a282d6d1dd64f/EchoAmbiguity.lean#L52)

### 8.2 An additive reading across a contact

Let $`Z(u,v)=(u,-v)`$ and $`B(u,v)=(v,u)`$. For $`S=f(pZ+mB)`$ the symmetric products $`(SB+BS)/2`$ and $`(SZ+ZS)/2`$ are $`mfI`$ and $`pfI`$. Indeed $`ZB+BZ=0`$ and $`B^2=Z^2=I`$. If $`f^2(p^2+m^2)=1`$ the coefficients lie on a circle. With $`m,f\ge0`$ the first quadratic reading is nonnegative. Its sum over a list adds under concatenation even when the parameters change between samples. These identities permit a positive additive reading once the axes and samples have been provided. A common transported axis through an interaction and a calibration between different histories remain additional requirements.

> **Lean F29** · D [`axis_B`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L27) · D [`axis_Z`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L36) · D [`read_B`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L54) · D [`read_Z`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L57) · D [`read_circle`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L60) · D [`window_nonneg`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L89) · D [`window_append`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L94) · D [`window_mono`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_H/autonomous_collision/src/ClockAxis.lean#L99)

There is a concrete carried comparison on two distinct cells at integer addresses. For equal initial cell values $`x`$ and supplied sequences of unit turns $`q_j,r_j`$, the measured product of the conjugate first reading with the second is

```math
|x|^2\prod_{j<n}\overline q_j r_j .
```

This follows by multiplication of the two cell recurrences. It also shows a residual ambiguity. A common unit turn $`h_j`$ applied to both cells cancels because $`\overline h_j h_j=1`$. The construction provides a relative phase on a transported pair. Calibrating it to an elapsed additive reading through arbitrary contacts remains open.

> **Lean F30** · C [`carried_reads`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-299/4df715cb85d3475490531dfd59ae0b49/CarriedClockPair.lean#L45) · C [`carried_energy`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-299/4df715cb85d3475490531dfd59ae0b49/CarriedClockPair.lean#L60) · C [`relative_turns`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-299/4df715cb85d3475490531dfd59ae0b49/CarriedClockPair.lean#L80) · C [`common_preparation`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-299/4df715cb85d3475490531dfd59ae0b49/CarriedClockPair.lean#L92) · C [`strict_variance_of_separated_rates`](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/candidates/CL-299/4df715cb85d3475490531dfd59ae0b49/CarriedClockPair.lean#L113)

## 9 From histories to observables

The trace quotient and the terminal test answer two different questions. The first preserves every specified future interrogation. The second keeps just enough information to certify one comparison against every split of a remaining budget. A detector can have a robust majority without a unique mark, as the strictly positive two-bin contributions illustrate. A register can have a unique mark at every step and lose its marginal rate under reset.

Paper G tests whether a state can be read from a restricted action, using equality on every input of one domain. Paper H tests whether a present regional read predicts its own future at a specified stride. Both use the same logical step as the continuation test. Two representatives of one observed class must agree after the proposed operation. None of these tests selects the physical apparatus, a universal reset, or a conversion from contact number to laboratory time.

## References

- **[nerode]** F. Gécseg and M. Steinby. *Tree Automata*. §1.5, definition preceding Theorem 1.5.6. [arXiv 1509.06233](https://arxiv.org/abs/1509.06233).

- **[phase]** V. Elser, T.-Y. Lan and T. Bendory. *Benchmark problems for phase retrieval*. [arXiv 1706.00399](https://arxiv.org/abs/1706.00399).

- **[alphabet]** T. Bendory, D. Edidin and I. Gonzalez. *Finite alphabet phase retrieval*. §2. [arXiv 2301.10647](https://arxiv.org/abs/2301.10647).

## Sources and scope

**Place in the series.** The [Foundation paper](https://github.com/antaris82/b-ary_tree/tree/402f8eb9f724ab6bcdadc884c2a739bef78705ce/Topics/Foundation/paper) supplies finite words and arithmetic. [Paper A](https://github.com/antaris82/CNNA-Research/blob/8b043507a002faa25fad26d32ff1ecc9f0985a18/evidence/chatgpt/cnna-paper-a-omega-merged/CNNA_Paper_A_EN.pdf) develops the energy space and sectors. B treats constructive logic and analysis, C the algebraic structures, [D1](https://github.com/antaris82/CNNA-Research/blob/2f9a29e5a8b808f4a0990abc1799fa0f4101ef0f/evidence/chatgpt/paper-d1-hs-5f770d23/CNNA_Paper_D1_EN.pdf) the spectral calculations and D2 the time evolution. We use [Paper E, draft R3.1](https://github.com/antaris82/CNNA-Research/blob/3c5a909fe846647f633da67c19603b675112b9cc/evidence/chatgpt/paper-e-r3-1-5f770d23/CNNA_Paper_E_R3_1_Lean.pdf) as the reference for the apparatus. G tests descent through a restricted action. H tests survival under a changing depth. The Haar multiplicity used in D1 counts modes. A register here counts threshold crossings.

**Source revision.** [d78726ea42cc091791aaee126b2063b10414bc37](https://github.com/antaris82/CNNA-Research/tree/d78726ea42cc091791aaee126b2063b10414bc37).
See the [series plan](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/PAPER_PLAN.md), the [interface register](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_INTERFACES.md) and [the trace handoff](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_E_CANDIDATES/HANDOFF_REVIEW.md), [the phase and counter bridge](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/BRIDGE.md) and [the sampling analysis](https://github.com/antaris82/CNNA-Research/blob/d78726ea42cc091791aaee126b2063b10414bc37/knowledge/reports/EF_D2_BRIDGE/2026-12-19/README.md).

**Verification.** Lean 4.35.0. The native project uses its own number system without Mathlib. The separate comparison project uses Mathlib. Letters next to links identify source layers. A link can support one step of an argument. Mathematical reformulations, alternative proofs, physical interpretations and comparisons in prose have no blanket Lean certificate. The review archive maps each link to a source hash and declaration and distinguishes stored evidence from fresh checks. An update, a reset or a clock calibration is part of the specified experiment. The results do not derive a universal single-outcome law.

**Editorial responsibility.** Jan Seeck, editor. Manuscript synthesis and code cross-check by ChatGPT (OpenAI). Formal contributions are attributed in the linked CNNA records. Claude and Dot reviewed both drafts. This edition incorporates their comments. It carries no release decision.
