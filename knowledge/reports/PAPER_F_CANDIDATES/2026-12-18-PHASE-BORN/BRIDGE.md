# Paper E and F | Does a first response suppress its competitors?

[Follow-up on adaptive access, symmetry and switching times](ACCESS.md) covers CL-137 through CL-142.

Native research drafts, 18 December 2026. CL-127 through CL-142 are open proposals on this branch. Their status requires independent adoption, verification and integration. [Phase, duration and two actual outlets](DURATION.md) continues the investigation in CL-143 through CL-149. The older [report](REPORT.md) and its comparison sources document the earlier calculation.

## What changes when a record forms?

Distinguish a stored amplitude, a fresh energy increment, a cumulative threshold crossing and an independently amplified physical event. Three experiments separate them.

* Change only the already outgoing record, leaving the source and future operations fixed. In the coupled outlet the first record can switch sides at constant energy without affecting any future fresh read.
* Change what was taken out of the active source by a specified writer. The remaining amplitude in another mode can decrease, vanish or grow. Two nominally identical losses can have opposite effects.
* Keep the whole dynamical law fixed and inspect a single trajectory after the first one-sided write. In both the protected reserve example and the rotating outlet a second channel subsequently acquires energy. A first one-sided write cannot serve as a general exclusion theorem.

These statements concern distinct native systems. No axiom equates any one of them with an ideal one-electron preparation. A threshold supplied by the observer is an extra read rule.

## CL-133 | Which part of the state has causal influence?

[Stored influence](NativeStoredInfluenceDraft.lean) uses the linear isometric step of CL-130. A previously emitted bin at age $j$ is translated to age $j+1$. The difference of two states related by changing this bin follows the same shift. It is always orthogonal to the new bin. The proof of `no_stored_feedback` allows an arbitrary common sequence of unit rotations and an arbitrary background, including inlet excitations. The two schedules must agree. For a fixed schedule, compose the equality to handle any finite list of such changes.

In `swap_control` a quarter turn on one outgoing bin preserves the total energy, the source coordinates and the other bins. It exchanges the two CL-109 energies read from that bin. In `swap_first_exclusive` this changes an actual first left-only read into a right-only read. All future fresh register energies coincide, term by term. This is a mathematical intervention on an outgoing mode. It is not a physical operation on a finished avalanche. Cumulative totals including the changed past can of course differ.

[Return bound](NativeReturnBoundDraft.lean) gives a quantitative result along the unmodified trajectory. Set $z=c+is$ equal to the oriented sibling multiplier, $r=a^2$ equal to the CL-104 surviving energy fraction and $m_n=(1-r)r^n$. For unit $x$ let $w(x)=(1+\operatorname{Im}(x^2))/2$ and let $e_j(n)$ be the fresh energy read on side $j$ at zero-based index $n$. Then

$$
w(x)+w(xz)=1+c\,\operatorname{Im}(x^2 z),\qquad
e_j(n)+e_j(n+1)\ \ge\ \tfrac12 m_{n+1}s^2>0.
$$

For $y=x^2z$, the difference $2(1+c\operatorname{Im}y)-s^2$ is $(c+\operatorname{Im}y)^2+(\operatorname{Re}y)^2$. Rotating $x$ by a quarter turn covers the other side. The bound uses the decreasing outlet masses and the proof $s>0$. It proves `immediate_return` and `persistent_growth` at every finite index. It supplies no time-independent positive lower bound.

For $x=(1+i)/\sqrt2$ the first bin is exclusively left. The second right energy is $(1-r)r s^2$, hence

$$
P^6 e_R(1)\to 256,\qquad
\sum_{k<N(P)}e_R(k)\to\tfrac1{10}
\quad\text{if }N(P)/P^2\to\infty.
$$

The first result is `return_scale`. The second is `right_recovers_tenth` in the stored-influence file. A vanishingly small first return coexists with a macroscopic integrated fraction. These limits compare different horizons. They give no identification between the tree parameter $P$, distance, the speed of light, a response lifetime or a laboratory time.

## CL-134 | The existing protected round

[Reserve and bank](NativeReserveSuppressionDraft.lean) uses the existing `ffDRPProtectedRound` at a binary site. `old_bank_no_feedback` allows any background, any finite old bank in the stated encoding and every later fresh coordinate. Inserting that bank makes no difference. This separates old storage from the active transverse reserve.

At port index one the self amplitude is $c=-3/4$ and the transfer coefficient $d=7/32$. Prepare the two time slots $(c,c+2d)=(-3/4,-5/16)$ at once. The initial reserve is zero and `packet_dark` proves that both register projections vanish. No further drive is supplied. From `packet_emissions`, `single_then_both`, `coexist_forever` and `packet_decay`, substitution gives the following **amplitudes**.

| Protected round | Fresh left | Fresh right |
|---|---:|---:|
| 1 | 0 | 0 |
| 2 | $9/16$ | 0 |
| 3 | $-7/512$ | $49/512$ |
| $3+n$ | $(-7/512)(9/16)^n$ | $(49/512)(9/16)^n$ |

The old left coordinate persists at increasing age. Two slots in one initial state are an allowed input here. The result does not quantify over an independently defined single-object sector or imply that two macroscopic triggers fire.

## CL-135 | Competition through a common residual

[Sibling cuts](NativeCutCompetitionDraft.lean) connects a **chosen** direction $j$ of a balanced CL-102 sibling block to the actual CL-104 autocorrelation $a^n$. Its orthogonal residual stays fixed. The resulting compression is a semigroup. `actual_balance` gives the sum of residual-block energy and outgoing energy. `actual_reads` gives

$$
A_j(n)=a^n A_j,\qquad A_i(n)=A_i+\delta_n A_j,
\qquad \delta_n=\frac{1-a^n}{P-1},\quad i\ne j.
$$

When $A_i=-A_j$, the other amplitude is multiplied by $1-\delta_n$. For $A_i=A_j$ it is multiplied by $1+\delta_n$. The same laws hold with the roles exchanged in a second experiment. For $P=4$ the two balanced inputs $(1,1,-1,-1)$ and $(1,-1,-1,1)$ have the same energy, the same initial squared reads and the same outgoing vector at every time when connected at index zero. The squared read at index one is respectively above and below one at every positive finite time. These nonorthogonal reads cannot be summed as disjoint channel energies. The proof does not activate both connections simultaneously.

### An exact aggregate law for the competing reads

[Collective competition](NativeCollectiveCompetitionDraft.lean) isolates what the chosen outlet suppresses for **every** balanced input. Let $S_j(n)=\sum_{i\ne j} A_i(n)^2$ and let $D$ be the CL-102 residual orthogonal to the selected direction. For $P\ge2$ the factor that converts the sum of all the squared reads to the block energy is $(P-1)/P$. Pythagoras and the unchanged residual give

$$
(P-1) S_j(n)=P\,E(D)+a^{2n}A_j^2,\qquad
(P-1)[S_j(0)-S_j(n)]=E_{\rm out}(n)=(1-a^{2n})A_j^2.
$$

The native endpoints are `collective_split`, `collective_outlet` and `strict_every_step`. The sum decreases strictly at every finite step if $A_j\ne0$. At zero selected amplitude all reads stay fixed. The same relation holds for any choice of $j$ in separate experiments. $S_j$ is a sum of overlapping quadratic reads. Adding it to the emitted energy as another independent energy reservoir would double count. The orthogonal part $D$ is untouched, and a particular neighboring read can still grow.

Two consequences follow algebraically. At fixed arity the residual gives the limiting floor $P\,E(D)/(P-1)$. Across arities, even arbitrarily long waiting cannot suppress more than $A_j^2/(P-1)$ of this sum. For a family of bounded input energy the absolute decrease therefore vanishes uniformly in time as $P$ grows. This leaves relative effects on individually weak responses possible. The bound is specific to one connected direction and does not cover simultaneous adaptive connections.

[Exact controls](bridge_replay/collective.py) propagate all individual amplitudes separately over 44,520 transitions on balanced blocks of arities 2 through 5. The sum fell on every one of the 36,168 steps with nonzero selected amplitude. The 8,352 dark steps left the sum fixed. These are test counts, with no frequency interpretation.

[Ordered writers](NativeWriterSuppressionDraft.lean) compares the unmodified input read by B with the same input after the actual protected sibling writer A and an arbitrary delay. B is an explicitly scheduled second rank reflection on a fresh mode. The two directions have overlap $-1/18$. Their write amplitudes are

$$
A\text{ then }B:\quad u=\tfrac23 a-\tfrac1{18}b,\quad v=b+u/18,
\qquad B\text{ then }A:\quad b,\quad \tfrac23 a.
$$

For $(a,b)=(323,-12)$ the undisturbed B read is $-12$ and A changes it to zero. For $(1,0)$ it changes from zero to $1/27$. Both are exact substitutions, with general witnesses in `exact_suppression`, `reverse_suppression` and `induced_response`. The separate alternating protocol uses fresh orthogonal ages, preserves global energy and every earlier record, and satisfies $y_0=u$, $y_1=v$, $y_{n+2}=y_{n+1}/18$. The whole later sequence can vanish for tuned data or remain nonzero at every finite stage. The schedule and choice of modes have been specified.

### How much suppression is possible in both orders for one preparation?

Keep the input fixed. Let $u=2a/3-b/18$ and $v=b$ be the two amplitudes each writer would read first, and put $d=1/18$. The second reads in two separate order experiments are $v+du$ and $u+dv$. The forward protocol allows any delay. The reverse experiment uses a distinct storage slot and applies the other writer immediately. The slot index in the latter experiment is not an extra elapsed time. The theorem `order_identity` gives

$$
(v+du)^2+(u+dv)^2=(1-d)^2(u^2+v^2)+2d(u+v)^2.
$$

The sum on the left compares two runs. It is not a single energy budget. The sharp ratio to the sum of the two first-read squares is at least $289/324$ for a nonzero input. Complete cancellation of the second read in both experiments is impossible on that input. The direct constructive statement `no_double_cancellation` implies $a=b=0$ from both second reads being zero. The lower bound is attained for $u=-v$ as realized in `matched_order_suppression`. For example $(a,b)=(17,-12)$ gives first reads $12,-12$ and second reads $-34/3,34/3$. The reciprocal reduction in each squared read is $35/324$. Inputs with $u=v$ increase both read magnitudes. Neither comparison assumes a threshold or a single indivisible excitation.

### A conditional trigger interval for the two ordered reads

This is an algebraic corollary outside Lean. Apply the same rule to the two fresh reads, with a trigger at squared amplitude at least $T$. For the same fixed input, each channel must trigger if it is first and miss if it is second. These four inequalities are equivalent to

$$
\max\{(v+du)^2,(u+dv)^2\}<T\le\min\{u^2,v^2\}.
$$

Write $X=\max(|u|,|v|)$, $Y=\min(|u|,|v|)$. Zero and same-sign cases close the interval. For opposite signs, $(X-dY)^2-(Y-dX)^2=(1-d^2)(X^2-Y^2)\ge0$. Since $X-dY>0$, the interval is nonempty exactly when

$$
uv<0,\qquad 18X<19Y.
$$

For $u=-v=12$ the interval is $(1156/9,144]$. At $T=136$ the second response remains nonzero and subthreshold in either order. The chosen value of $T$ has no native calibration here. The boundary $18X=19Y$ gives an empty interval even at exact equality. In the separate alternating protocol the geometric decay of all later amplitudes ensures that a second miss then persists under this fresh-read rule. This last observation uses the specific forward alternating schedule. It does not extend to an arbitrary input stream or to cumulative triggers.

[Exact rational check](bridge_replay/threshold_control.py) compares the four inequalities with the criterion on all 40,401 integer pairs in the box from $-100$ through $100$ in each input coordinate, and checks both boundary orders. The 784 feasible pairs in this box are a test count. No sampling law has been assigned.

## CL-136 | A general obstruction to inhibition independent of relative sign

[Sign balance](NativeSignObstructionDraft.lean) considers $Q(x)=\sum_{n\in W} E(T_n x)$ for any finite list of times, common additive observations $T_n$ and the native quadratic energy. Pythagoras and polarization give

$$
Q(x+a)+Q(x-a)=2Q(x)+2Q(a).
$$

If both perturbed reads are at most the baseline, both equal it and the added signal is invisible in that window. If either is strictly below a threshold already reached by the control, the other is strictly above it in that window. With a non-strict baseline crossing, the constructive conclusion excludes the joint failure of both signs. With a strict crossing it gives a disjunction. `two_sign_trigger_obstruction` additionally requires that the proposed trigger is present in both sign variants.

[Silent control](NativeSilentControlDraft.lean) makes the comparison energy-matched. For $x=P_r x$ and $a\perp x$, a constructed dark edge scaled by $\sqrt{E(a)}$ provides $s$ such that $x+s$ has the same energy as either $x\pm a$ and the same observed history as $x$. This uses a common finite list of cuts containing every primitive word letter and observation cut. The lengths, times and windows can vary. Accessibility of both signs and of the control by a specific source is a separate question.

A candidate mechanism must therefore specify a restricted family of phases, a change in the active state or observation law, or some other demonstrable failure of these hypotheses. A state-dependent update deserves its own derivation. An equal-time or delayed common **linear** evolution by itself preserves the sign identity.

## CL-127 to CL-132 | How phase enters the record

The original basis of [Paper E](../../PAPER_E_ENERGY_WEIGHTED_CHANNELS.md) is a quadratic energy identity. [QuadraticEnergyDraft](QuadraticEnergyDraft.lean) connects Haar pairing, orthogonal residuals and Pythagoras to the CL-109 split and the CL-104 tail. [SequentialEnergyDraft](SequentialEnergyDraft.lean) gives a competing read after a writer. [ReferenceIncrementDraft](ReferenceIncrementDraft.lean) treats the reference increment.

| Task | Native derivation and controls |
|---|---|
| CL-127 | [Variable grid](VariableGridDraft.lean) extends a complementary count on a fixed rational mesh to varying inputs. The mesh and seed are given. |
| CL-128 | [Binary counter](NativeBinaryPhaseCounterDraft.lean) decides inequalities on the reachable quadratic carrier. [Memory control](NativeCounterControlDraft.lean) proves noncollision and one count per step for interior complementary rational carried seeds away from $1/2$. For the binary axis the carried rate tends to $1/2$. Resetting each tick instead, at seeds $7/8$ and $1/8$, yields at least $2n$ and at most $n$ left counts respectively over $3n$ steps. Reset convergence is not claimed. |
| CL-129 | [Native sampling](NativeSamplingMomentDraft.lean), [beat](NativeSiblingBeatDraft.lean), [denominator](NativeBeatDenominatorDraft.lean), [limits](NativeOutletLimitDraft.lean), [comparison](NativePhaseComparisonDraft.lean), [positivity](NativeSiblingPositiveDraft.lean) and [time windows](NativeEventWindowDraft.lean) yield the second harmonic and the distinct clock controls below. |
| CL-130 | [Sibling word](NativeSiblingWordDraft.lean), [rotating outlet](NativeRotatingOutletDraft.lean) and [coupled read](NativeCoupledReadDraft.lean) bind the actual phase, step, bin amplitudes and simultaneous read. |
| CL-131 | [Quadratic boundary](NativeSiblingReadBoundaryDraft.lean) and [fixed reference](NativeFixedReferenceDraft.lean) distinguish a free two-mode input from a fixed reference. |
| CL-132 | [Event window](NativeEventWindowDraft.lean), [sharp bound](NativeSharpThresholdDraft.lean), [balanced input](NativeHalfMissDraft.lean), [threshold law](NativeThresholdLawDraft.lean) and [obstruction](NativeThresholdObstructionDraft.lean) establish the scope of cumulative triggers. |

### Clock and model choices

With $P=b+2$, write $m(u)=(\sqrt{1-u^2},u)$, $u=1/P$ and $v=u\sqrt{1-2/P}$. The doubled step is $z=(m(u)\overline{m(v)})^4$ in the native rotation algebra. For two distinct children at $P\ge3$, the calibrated cross term of one actual superposition after $2n$ applications of the sibling word realizes this phase orbit. The nondegenerate calibration excludes $P=2$. In the constructed joint step both CL-104 quadratures advance and only the remaining source rotates. Earlier outgoing bins keep their phases. A CL-109 read on each age gives the same sum as the time sequence. This is a fixed synchronized realization. Neither the synchronization nor the orientation follows uniquely from the two subsystems.

For $\lambda=(P-1)/P^3$, $a=1-8\lambda(1-\lambda)$, $r=a^2$, the native proofs give

$$
P^2(z-1)\to 4i,\quad P^2(1-r)\to16,\quad P^2(1-rz^2)\to16-8i.
$$

For $N/P^2\to\infty$, e.g. $N=P^3$, the unnormalized finite moment converges,

$$
J_N=\sum_{k<N}(1-r)r^k z^{2k}\to16/(16-8i)=4/5+2i/5.
$$

The residual $r^N$ tends to zero by the native tail bound. At $N=P$ both register energies tend to zero. At $N=P^2$ the eventual total is at least $15/16$. The axis yields $7/10$ left in the long window, versus $3/10$ with reversed orientation. The unweighted axis mean over all ticks at fixed arity tends to $1/2$. The original left weight is recovered on **every** input at fixed arity in the infinite window iff $z^2=1$. These are different read procedures. For the same step, the unit axis and its quarter turn have the same first energies and opposite eventual half-threshold sides at sufficiently large arity.

For independent unit modes $q,u$, a single quadratic read on the raw sum has uniform error at least $1/2$ for the target $w(q\bar u)$. Averaging over the sign of one mode forces the read to separate into row and column terms, whereas two choices per mode give the target table $((1,0),(0,1))$. A scaled total energy attains the bound. Calibrated contrasts can recover the cross term before further processing. With a fixed reference an exact quadratic read and a linear port are available. No unrestricted detector impossibility follows.

### What follows for counts?

`Reached` means that some finite prefix, including the empty one, meets a given threshold. The two sides can be observed at different times. Their combined finite energy stays strictly below one. For nonnegative thresholds, absence of double crossings for **all** unit inputs and rotations at fixed arity is equivalent to a threshold sum of at least one. Necessity uses a frozen rotation. For the actual sibling rotation at each arity, a single balanced input defeats every equal threshold. Both sides cross below $1/2$ and both miss at or above $1/2$.

Let $L=(1+\operatorname{Im}(x^2 J_\infty))/2$ at fixed arity. With complementary thresholds $t,1-t$, left is reached iff $t<L$, right iff $L<t$. Exactly one is equivalent to constructive apartness. A tie yields neither. For sufficiently large arity two inputs have identical sets of eventually reached thresholds on both sides and different initial weights. No function of those sets can recover the initial weights on all inputs. This leaves timing information available.

A probabilistic corollary, outside Lean, is that a common input-independent threshold distribution cannot repair that loss. Conditional uniformity on $[0,1]$ would give left probability $L$, generally different from $w(x)$. An atom at the tie can cause misses. No random threshold, Born law or autonomous choice of a first physical event has been derived.

## Evidence and bounds of the search

The [native inventory](bridge_replay/inventory.json) indexes every Lean file in the 38 source directories of the native lakefile. The 2,620 files were searched by declaration and topic. The list records the central source anchors. The review also checked the catalogue, candidate copies and research reports. This is a source search and targeted proof review, with no assertion of a semantic proof about every conceivable CNNA update.

The earlier `ff_shared_dark_other_reopens` already reopens a dark channel in two rounds. `ff_entry_unit_both_records_persist` retains first-entry weights $4/9,1/9$ on a common initially dark unit state. `ff_genesis_stored_no_future_feedback` concerns the dual bank, a different operator from the protected round. `ff_foil_pulled_feedback_read_locked` assumes compatibility with the pulled projection. The integrated [CL-111 contrast](../../../../PHASE_III/Phase3_0214/CL111Pulled.lean) supplies a contrast weight and an evolution rule. The sign of a tangent alone does not determine a finite update. None of these statements derives a physical propagation speed from cone disjointness on the tree.

The decisive remaining experiment is to derive an accessible set of joint source and detector states and a **specific active path** from one nascent write to the other port. At fixed total energy and the same incoming history compare future fresh reads with that path enabled and disabled. A physical single-event claim needs a derived activation and stabilization law, both orders, and controls for no event, delayed reactivation and multiple independent records. The suppressed sign, the threshold, the first trigger time and exhaustion of one indivisible unit cannot be assumptions of that claim.

### Reproduction

The native source inventory was unchanged across `0df035d`, `435c292`, `1326727` and `f417b56`. Lean 4.35.0 recompiled the 38 isolated drafts against built native prerequisites, with one `leanchecker` replay per draft and named axiom checks including the explicitly declared private helpers. [Status and SHA-256 digests](bridge_replay/status.json) cover 959 named declarations and a dependency closure of 1,162 native modules. [Axioms](bridge_replay/named_axioms.log) and [replays](bridge_replay/kernel_replay.log) are separate from the catalogue gate. This was a targeted check, with no full-project rebuild, no new audit module and no Mathlib build. All named axiom sets are subsets of `{propext, Quot.sound}`. Historical comparison files and old logs remain unchanged as provenance. The following replay covers these 38 modules. The additional 15 drafts have a separate [replay](DURATION.md#reproduktion-und-status).

From the root after building the required native prerequisites, with a fresh external output directory and only native prerequisites on the Lean path, run

```sh
f=knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/bridge_replay
python3 -B "$f/inventory.py"
lake env python3 -B "$f/replay_native.py" "$(mktemp -d)"
python3 -B "$f/competition.py"
python3 -B "$f/collective.py"
python3 -B "$f/access.py"
python3 -B "$f/threshold_control.py"
python3 -B "$f/controls_native.py"
```

[Competition controls](bridge_replay/competition.log) use exact rational port and writer arithmetic, then a 55-digit matrix evaluation and floating-point angle checks. The right coordinate is the newer minus the older port emission divided by two. The [counter and clock controls](bridge_replay/controls_native.log) include 3,072 exact binary steps. Numerical checks do not replace the proofs.

The present catalogue proposal replaces the staging in PRs #62, #63 and #64. It takes the existing obligation rows forward against the catalogue on 9a30ee4. Do not combine these deltas. The next eligible author must reserve the task, adopt or correct the drafts, run the prescribed checks and seal a candidate. Verification, acceptance, integration and paper release are separate.
