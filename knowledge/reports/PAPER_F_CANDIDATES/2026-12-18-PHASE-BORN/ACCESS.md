# Paper E and F | Access to a competitor after a first response

Research proposals CL-137 through CL-142, 18 December 2026. All are open on the draft branch. See [the underlying coupling](BRIDGE.md) for CL-127 through CL-136. The main distinction is between a positive fresh output, the first crossing of a cumulative threshold and a stable detector event. Only the first two have criteria in the switching model.

## CL-137 | A fixed competitor remains accessible

Use a balanced CL-102 sibling block of arity $P\ge2$. Put $\rho=1/(P-1)$. The evaluation directions $V_i$ have unit energy and off-diagonal overlap $-\rho$. Write $A_i$ for the read along $V_i$ and $D_j=A-A_j V_j$ for the orthogonal residual relative to $j$. For a realized attachment to $i$ lasting $m>0$ ticks, $b=a^m$ where $0<a<1$ is the CL-104 surviving amplitude. The CL-135 compression is

$$
A'=A-(1-b) A_i V_i,\qquad L_i=(1-b^2)A_i^2.
$$

Here $L_i$ is the CL-104 outgoing energy of this attachment. Each visit uses a fresh outlet with no reinjection. We concatenate these compressions, using the exact energy identity at every step. This specification has no separate microscopic law choosing the next site or switching time. In particular it does not prove a joint autonomous realization of arbitrary sequences of fresh outlets in a single native detector.

[Residual motion](NativeResidualAccessDraft.lean) gives for $i\ne j$

$$
D_j-D'_j=(1-b) A_i(V_i+\rho V_j),\qquad
(1+b)E(D_j-D'_j)=(1-b)(1-\rho^2)L_i.
$$

The native endpoints **motion_shape**, **actual_motion_cost** and **residual_unchanged_iff** use the actual block and tail energy. This is the norm squared of the **change** of $D_j$. It does not assert any sign for $E(D_j)-E(D'_j)$. At $P=2$ the two lines coincide, and the change vanishes. At $P\ge3$ an attachment to a different site changes $D_j$ exactly when it emits energy. Repeating $j$ leaves $D_j$ intact. The orthogonal subspace itself stays fixed throughout this model.

[Finite histories](NativeReturnWitnessDraft.lean) allow arbitrary sequences of labels with positive durations. The predicate **onlyAt** is a test of the realized history. No restriction is imposed when defining the dynamics. Under this test, every non-$j$ attachment is dark and acts as the identity. All $j$ attachments compose. Thus there is a total dwell $N$ such that the active state is exactly the state produced by $N$ ticks on $j$ alone. The result also applies to a word produced by a state-dependent controller if each realized step has the stated form. A competitor which was exactly dark must reopen when probed after an intervening nonzero $j$ attachment if no other direction has emitted.

[Persistent competitor](NativeLiveCompetitorDraft.lean) proves a stronger fact. For every balanced preparation with $A_j\ne0$ there is **one fixed** $i\ne j$ working for **every** finite history that so far emitted only at $j$. Indeed $D_j$ is balanced with zero $j$ coordinate. The finite sign argument finds $i\ne j$ with $A_j(D_j)_i\le0$. Thus

$$
 A_i(N)=(D_j)_i-\rho a^N A_j,\qquad
 A_i(N)^2\ge \rho^2 a^{2N} A_j^2>0.
$$

Under the stated hypothesis this $i$ cannot even have been probed for positive duration. Probing all competitors forces some other label to emit. See **persistent_competitor**, **excluded_direction**, **full_sweep_obstruction**. This says nothing about a macroscopic trigger. The lower bound tends to zero with growing dwell.

## CL-138 | A controller cannot infer an untouched contrast

[Adaptive histories](NativeBlindAccessDraft.lean) use a deterministic choice of label and duration from all previous signed incoming reads, labels and durations. A duration-zero query still reports a signed read here. This information model is stronger than observing squared amplitudes.

**history_iff** proves that adding a balanced perturbation produces the same history exactly when that perturbation vanishes on all visited coordinates. The difference remains unchanged, with the same outgoing vectors on that history. **access_iff** yields a sharp recovery criterion on the balanced input space. At most one coordinate can be unvisited. With two unvisited coordinates their signed difference is invisible. This sufficiency concerns signed data only.

For any first choice $c$ of positive duration $m$ and any two other labels $i,j$, take $x=-\rho a^m$ and $V_c\pm x(e_i-e_j)$. **first_swap** gives equal input energy and identical first output vector but remaining reads $(2x,0)$ and $(0,2x)$ at the two unvisited labels. The same next probe of $i$ can therefore produce positive or zero energy. The information available to the controller matters even when its rule is nonlinear.

## CL-139 | Symmetry and simultaneous modes

[Exchange and clock tests](NativeExchangeLockDraft.lean) cover general deterministic updates, including time dependence and internal detector memory. If the **whole** initial state is fixed by exchange, the update commutes with exchange and the event test transforms with the two labels, the two full-history event predicates are equivalent. Equal initial read energies alone are insufficient. For the four-site input $(1,1,-1,-1)$ exchanging the order of two equally long sequential attachments preserves the emissions by operation number and the residual energy. The first-served active read exceeds the second by $4\delta^2$, with $\delta=(1-a^m)/3$.

A different control uses $(x+y,x-y,-x+z,-x-z)$ with common and contrast clocks $m,n$. The block energy is $\tfrac32(2x^2+y^2+z^2)$. **coupled_energy** gives the exact balance for the two attenuated modes $x\mapsto a^m x$, $y\mapsto a^n y$, and unchanged $z$. Symmetric state-dependent timing still preserves the obstruction for $y=0$. At $m=n+t$, the second read vanishes exactly for $y=a^t x$. Starting with $x=1,y=a^t,t>0$, increasing the contrast clock by just one tick at fixed common clock makes that read positive again. The clocks and mode connections are specified. The zero concerns the active projection.

## CL-140 | The price of influence from the old register

[Memory cost](NativeMemoryCostDraft.lean) treats an additive energy-preserving map applied both with and without a separate mark $y$. Let $B,W$ be the fresh energy without and with the mark. Suppose the separately evolved mark retains all but at most $\varepsilon$ of its own energy in a cut orthogonal to the target. Then

$$
(W-B)^2\le2\varepsilon(W+B).
$$

At zero leakage the opposite projection is identical. **autonomous_lock** proves this for all later times for the specified old right-hand stored packages in the actual binary protected rounds. **register_threshold_survives** preserves an initial crossing at $T\le B$ if $2\varepsilon(T+B)<(B-T)^2$. A bound on the total energy of a register that also contains background would be insufficient.

If the inputs are orthogonal, the map preserves their pairing and the reference has zero projection onto the old cut at the time of comparison, full cancellation requires $B E(x)\le(E(x)-B)\varepsilon$. The cost can be sharp in an orthogonal three-direction comparison. Take target, outside and old coordinates in that order. The endpoint vectors $(1,1,0)$ and $(-1,1,d)$ are orthogonal, the target cancels, and both sides of the bound are two at leakage two. This algebraic example does not identify a reachable DRP trajectory.

## CL-141 | Positive output and a single threshold crossing can coexist

[Dwell and budget](NativeDwellBudgetDraft.lean) uses the **same** initial pair $(1,-1,0,\ldots,0)$ in both orders. Its energy is $2(P-1)/P$. Set the cumulative threshold at half this value. This is an extra read rule. After attaching either of the two occupied directions first, its emitted energy is $1-a^{2m}$. It exceeds the threshold exactly when $P a^{2m}<1$. In that case the entire sum of all fresh outputs in any finite continuation is below the same threshold. **ledger_exact**, **either_first** and **finite_dwell** prove the budget and finite sufficiency using the native Bernoulli bound. **positive_other** shows that an immediate subsequent probe of the other occupied direction nevertheless emits positive energy at every positive duration.

An analytical clock consequence follows outside Lean. Strict majority requires $m>\log P/(-2\log a)$. Since $a=1-8g(1-g)$ and $g=(P-1)/P^3$, the critical dwell is asymptotic to $P^2\log(P)/16$. Fixed multiples of $P^2$ eventually fail this strict test. This concerns the uninterrupted first dwell on this family.

## CL-142 | Equal dwell still has a first operation

[Alternating access](NativeAlternatingAccessDraft.lean) takes the same positive duration $m$ for each visit and alternates the same two labels. Put $b=a^m$, $d=(1-b)/(P-1)$, $H=(1+b)^2+d^2$. In the order of the next and following ports the active pair advances by $(x,y)\mapsto(y+dx,bx)$. With

$$
F(x,y)=(1+b)^2(x^2-y^2)-2d(1+b)xy
$$

the finite identity **one_turn** gives $F(x,y)+F(y+dx,bx)=H(1-b^2)x^2$. Thus **opposite_bias** proves for every finite number $N$ of visits to the opposite pair

$$
H(L_{\rm first}(N)-L_{\rm second}(N))+(-1)^NF(x_N,y_N)=2d(1+b),
$$

where the two $L$ values sum the actual emitted energies by label, and the first label is the one served first. The remainder is essential at finite time.

**Analytical limit beyond the Lean endpoints.** The input equals $(P-1)(V_i-V_j)/P$ and the evolution stays in that span. For $P>2$ the two-coordinate Gram matrix has determinant $1-\rho^2>0$, so convergence of these coordinates to zero implies convergence of the whole active block to zero at fixed arity. From $x_{n+2}=b x_n+d x_{n+1}$ and $b+d<1$, the maximum of two successive absolute $x$ values is multiplied by at most $b+d$ every two steps. The other coordinate obeys $y_{n+1}=b x_n$. For $P=2$ the opposite pair stays on its single line and decays by $b$ per visit. Consequently the outgoing total tends to the initial energy, with a strictly positive limiting difference

$$
\Delta=\frac{2d(1+b)}{(1+b)^2+d^2}.
$$

At half the input energy the first label must cross in finite time, and the other can never reach that level. More generally any threshold strictly between the two limiting totals works. A threshold strictly below both positive limits gives two eventual crossings. One above both gives none. Equal service still has a preferred first label. Reversing the start exchanges the outcome. An equal mixture of the two orders cancels the signed bias but prescribes a distribution over orders.

For one tick per visit, $\Delta\sim8/P^3$. At $P=4$ the two cumulative energies after visits A, B, A are about 0.756792 and 0.455534. The threshold is 0.75. The first label ends with about 54.81 percent of the energy. The gap vanishes with increasing arity. These are energy fractions and a protocol-dependent crossing result. The order and the physical validity of the threshold have not been derived.

## Evidence and open question

[Controls](bridge_replay/access.py) and [output](bridge_replay/access.log) independently evaluate the projective updates. They use rational arithmetic for motion, finite sweeps, the two orders, hidden pairs, memory inequalities and 1,440 alternating prefixes. Large-arity clock estimates use decimal logarithms or floating-point iteration as labelled. The [native inventory](bridge_replay/inventory.json) is unchanged. The existing [CL-111 contrast](../../../../PHASE_III/Phase3_0214/CL111Pulled.lean) is zero on equal pulled energies. Its supplied contrast coefficient and a conditional Cayley step do not select a clock. The earlier protected-memory tests are in [BRIDGE.md](BRIDGE.md).

All eight new files are isolated native drafts. See [hashes and replay](bridge_replay/status.json), [axiom results](bridge_replay/named_axioms.log) and [kernel logs](bridge_replay/kernel_replay.log). Use the reproduction commands in BRIDGE.md plus the access control script. Compare the exact checked tree against the live catalogue before any publication. Adoption by an eligible author and independent review remain open.

The next discriminating test is to obtain a time ordering or a genuinely simultaneous coupling from a reachable joint detector state, keeping both the input and the read rule fixed under exchange. A model that supplies only the first stored label cannot recover an unvisited contrast. History-dependent change of the active law and a physically derived activation and stabilization criterion would require further evidence. No one-electron sector, spacetime propagation speed, Born distribution or fundamental randomness is established here.
