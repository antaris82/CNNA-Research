# Closed return, retention budget and the lifetime of a dark read (Paper E/F)

**Scope.** Continuation of CL-104, CL-150–154 and CL-155–158. Working proposals CL-159–162. The new isolated sources are [NativeClosedReturnDraft.lean](NativeClosedReturnDraft.lean) and [NativeRetentionFeedbackDraft.lean](NativeRetentionFeedbackDraft.lean). They use the actual native Haar completion, the paired lateral site and the calibrated CL-104 foil word. They are outside the registered libraries. The proposal is not an independently reviewed candidate, an integration or a paper release.

## 1. Close the transport route, not the measurement rule

Let $U$ be the shared bank mode of the five-port witness in `NativeO6ConcurrentDraft`, and let $X_j,Y_j$ be the two outgoing lateral ladders. Write $a=\mathrm{cl104A}(b)$, $q=\mathrm{cl104Beta}(b)$; their native relations include $a>0$, $q\ne0$, $a^2+q^2=1$. The inverse lateral word on the first site $L_A^{-1}$ sends $X_1$ to $X_0$ and fixes $U$ and the other arm. Define the same round at every tick,

$$T=F_B F_A L_A^{-1},$$

where each $F$ is the actual CL-104 outlet step on its site. This is a fixed, specified topology/order of native words, not an emergently selected interaction. No state-conditioned operator, threshold, clamp, random variable, resource indivisibility, selection or reset is used. In particular, the inverse lateral word is not the inverse of the *whole* contact. The right outlet remains open. The whole-space pairing, additivity and homogeneity follow from the corresponding native laws (`round_pair`, `round_add`, `round_scale`).

Let $u=\langle U,z\rangle$, $r=\langle X_1,z\rangle$, $v=\langle Y_0,z\rangle$. By `back_read` and `round_reads`,

$$d=au-qr,\qquad r'=qu+ar,\qquad e'=qd+av,\qquad u'=ad-qv.$$

Here $e'=\langle Y_1,Tz\rangle$ is the competing fresh read. These identities hold for **every** full state, not only a selected two-mode ansatz. With an empty right inlet ladder and empty right slot initially, `right_inlet`, `right_slot` and `clean_orbit` derive the same emptiness on every round, with no resetting. Thus $u'=ad$, $e'=qd$. In contrast to the open records in the previous construction, the old $X_1$ now really affects the next competing response:

$$\langle Y_1,T(z+tX_1)\rangle-\langle Y_1,Tz\rangle=-tq^2.$$

This is `direct_feedback`. Its coefficient derives from transport and the two contacts. The phase-dependent sign is not a switch. It allows complete cancellation of the right read whenever $au=qr$ and $v=0$.

## 2. Cancellation has a lifetime; the stored component is not protected

Prepare the coherent unit state $z=qU+aX_1$. This preparation already has an $X_1$ component, so it is **not** an empty-detector, source-only preparation. No claim is made that the tuned relative phase is autonomously reached from a generic incident signal. The first round gives $r'=1$, $u'=e'=0$. The global unit energy and the normalized $X_1$ read imply the *full* state is exactly $X_1$ (`unit_on_axis`, `full_return_state`), not just a local reading that hides a residual. One more round has

$$r''=a,\qquad u''=-aq,\qquad e''=-q^2.$$

Both the returning and competing reads are nonzero (`unit_dark_then_return`). Their exact energies, including the remaining active bank energy, are

$$a^2,\quad q^4,\quad a^2q^2,\qquad a^2+q^4+a^2q^2=1.$$

Thus a fully concentrated record at one tick can re-emit in the fixed return topology. The left entry no longer retains its unit energy; it is a recurrent mode, **not** a protected record. This counterexample does not purport to generate two protected clicks from one quantum. In the clean right-input sector, `no_two_dark` and `no_persistent_dark` prove for every tick that two consecutively vanishing fresh right reads imply that both active scalars $u,r$ at the start of those two rounds vanish. Indeed the first zero enforces $d=0$ and $u'=0$, then the second enforces $r'=0$; the exact rotation energy identity gives $u^2+r^2=0$. No nonzero two-mode active state can keep this outlet dark for two consecutive rounds. The conclusion concerns the read, not a thresholded stable event, and need not exclude spectator energy elsewhere.

## 3. Quadratic energy and the native clock

For the clean right input, the local active ledger is exactly

$$u_n^2+r_n^2=u_{n+1}^2+r_{n+1}^2+e_{n+1}^2.$$

`active_ledger` derives it from the calibrated unit rotation and the second outlet step. `orbit_ledger` telescopes it over arbitrary native unary time, without mean-field or independence assumptions. Global pairing is preserved even while this active energy drains out. The drained channel feeds away on the right lateral ladder; the recurrence tracks fresh read energies, not independent click frequencies.

With $P=r249P(b)$ the already formalized native sampling theorem gives $P^2q^2\to16$. `scaled_beta` explicitly reuses that theorem, and `scaled_return_energy` proves that the regenerated competing energy from the preceding tuned state satisfies $P^4(e'')^2\to256$ in the native `TreeR.ConvergesTo` relation. The record energy lost in that same round is exactly $q^2$, not $q^4$. Thus the one-round record loss has inverse-square arity scaling while the fresh competitor receives an inverse-fourth-power fraction at that instant. This does **not** turn the two-round dark bound into an absolute physical duration, or imply that cumulative leakage is fourth-order in a long window. A round here includes both contact words and the chosen reverse lateral transport; its identification with a measured continuum clock is an additional task.

## 4. General retention–feedback obstruction

Work over the native positive definite symmetric pairing $B$. For a unit future record axis $h$, a unit active/read axis $f$ orthogonal to $h$, and any $x$, successive removal of the two resolved components yields the exact Pythagorean identity

$$B(x,x)=B(h,x)^2+B(f,x)^2+B(w,w),\quad
w=x-B(h,x)h-B(f,x)f.$$

The operations here are native completion addition, difference and scaling. They are diagnostic, not inserted into the evolution. Let $T$ preserve all pairings and $r$ be any unit old record axis. Then

$$B(h,Tr)^2+B(f,Tr)^2\le1.$$

These are `two_axis_ledger` and `retention_bound`. If the old record is retained with unit resolved energy, the feedback coefficient to the orthogonal read is zero (`full_retention_silent`). A strictly positive feedback energy makes the retained energy strictly less than one (`feedback_cost`). If $T$ also respects addition and scaling, changing the stored amplitude by any $t$ at fixed remaining state $x$ cannot change the active read when full retention holds (`full_retention_no_edit`). The result applies between arbitrary times of a pair-preserving linear trajectory, and $h$ may be a moving record direction rather than the same spatial slot.

The stronger `retained_component` and `component_no_edit` do not require a one-dimensional normalized record axis. If an additive stored vector $r$ evolves into $Tr=y+z$ with $B(y,z)=0$ and $B(y,y)=B(r,r)$, positive definiteness implies $z=0$. Thus no read orthogonal to the entire retained component $y$ can detect an edit of $r$ at fixed remaining state. No tensor factor, external switch or indivisible resource is assumed. The argument does **not** rule out all stable information with changing energy, joint encodings in which modifying a label also changes the remaining state, nonorthogonal access, or a wider derived state-dependent dynamics. A proof of one of those mechanisms must identify its native structural origin instead of assuming a record-conditioned unitary.

## 5. Relation to the existing native programme

- `Phase3_0160.GenesisRecordFeedback.ff_genesis_stored_no_future_feedback` already has a protected stored-component silence law for the autonomous dual record; it remains a negative control.
- `Phase3_0193.GenesisFoilPulledFeedback.ff_foil_pulled_rotation_energy` supplies an earlier native pulled rotation; a rotation of a fixed pair is not itself a stored-response-dependent choice.
- CL-104 (`CL104Outlet`, `CL104TwoTick`) supplies the actual inverse lateral route, bank rotation, positive native coefficients and pairing laws. `NativeO6ConcurrentDraft` supplies the two-site word and the shared-bank probe law.
- CL-156–158 showed which future complement energies can cancel fresh reads and which transported records do not feed back. The newly closed word deliberately changes that route. The general bound identifies why simply closing the route while preserving full additive-record energy cannot provide autonomous inhibition.
- For Paper E, this is a precise obstruction to the proposed protected-additive-record feedback mechanism, not a no-go theorem for arbitrary measurements. For Paper F, it supplies the new two-round coherence test, exact finite-time ledger and native scaling. Neither exclusive-event Born probabilities nor genuine randomness follow.

The next concrete research target is a native persistent **joint** record–active encoding: two different record labels should each determine dynamically different accessible active subspaces, while label readout remains stable. Test whether the actual native reflections or transported cuts generate such an invariant decomposition, and whether it is arrived at from identical empty detector preparations. A freely specified controlled map or a postulated label-dependent cut is not evidence for emergence.

## 6. Reproduction

Run from the repository root with the pinned Lean 4.35.0 native environment and LEAN_PATH set to the existing native build:

```sh
d=knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/loop
lake env python3 -B "$d/replay/replay.py" /tmp/cnna-return-replay-new
```

The replay recursively checks source imports, compiles the necessary earlier isolated drafts, kernel-replays each, checks all new constants for disallowed axioms, and runs an independent exact-rational recurrence control. The separate audit text uses the compiler metaprogramming API only for evidence; the mathematical drafts do not import Lean or Mathlib. The [source and replay summary](replay/status.json), [axiom summary](replay/axioms.json) and [control output](replay/return_controls.log) bind the checks: 35 new theorems, 132 new declarations including generated/internal ones, no disallowed axioms, and 1,123 native dependency modules. All seven isolated modules passed the kernel replay without warnings. The Python controls use $u=qx$ so that all recurrence arithmetic is exact in rationals. Printed limit values are illustrative only; the symbolic limit is native Lean. Catalogue registrations remain open pending independent review.
