# Paper E · Review 17 and the existing proof obligations

The cross-check used [7a77065f](https://github.com/antaris82/CNNA-Research/commit/7a77065f19b27cbf99514951c8fdd2f5a8c04018) as its baseline. The [five canonical targets](https://github.com/antaris82/CNNA-Research/blob/d944735b7f02ec562bf75d074a3ae493f1c2b6ae/knowledge/catalogue_events/chatgpt/e9d253125de54f6b848a249484541784.json) for CL-311 through CL-315 retain their original scope. At that baseline CL-316 through CL-319 were proposed extensions. The catalogue replay for the revision being read determines their current status. This document assigns no claims.

## K1 · Three versions of the catalogue update

Event `e9d25312` on `main`, event `9394678b` in [Review 17](https://github.com/antaris82/CNNA-Research/tree/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir) and event `6e7fc07f` in the [earlier study](https://github.com/antaris82/CNNA-Research/tree/4c320aaa532d4d7156f89a192630b51c1a8848ba/knowledge/reports/PAPER_E/omega_reservoir) have the same immediate predecessor, `5766bac1`. Each uses the same five IDs. The canonical chain at the baseline includes only `e9d25312`. The replay function `review.catalogue_events` requires a single successor at every step. Importing either of the other events would create a fork and prevent the catalogue from rebuilding.

This study takes the additional sources from Review 17 and revises the accompanying documentation. The two historical catalogue events remain on their respective branches. Any update to the canonical chain requires a fresh event generated against the current catalogue, with the proposed IDs checked for availability.

## How the twenty modules relate to the five original targets

Each entry in the rightmost column denotes a file with prefix `Res17` and suffix `.lean`. The table lists each of the twenty additional modules once. The thirty-six shared base modules and the four modules in the addendum are counted separately.

| Topic | Target | Result and scope | Modules |
|---|---|---|---|
| Uniform bound over time | CL-313 | A second derivation gives a weaker bound for the same perturbation along the radiative orbit. | Loss, Damping, Uniform, Neighbourhood |
| One preparation at two contacts | CL-313 and CL-314 | For every prescribed tolerance there is a weak pulse train that fully rotates the resting meter. The same train keeps the weighted release of the radiative bank within that tolerance at all times. | Separation |
| Local oscillator energy and the three-input test | CL-316 | The graph energy accounts for the charge and an unchanged second mode. For inputs $0,t,-t$ and full transfer $ut=1$, the readout error satisfies $2e\ge r^2$ under the assumptions below. | Midpoint, Hamilton |
| Recovery of phase contrast | CL-317 | At $ut=1$ the input pairs $(t,t)$ and $(t,-t)$ give the same first emitted amplitude. The weights of the second stored output differ by $W(-t)-W(t)=4q^3rat$, where $a=\mathrm{cl104A}(b)$ and $q=\mathrm{cl104Beta}(b)$. This contrast persists at every storage age. The original phase ambiguity concerns the specified regional algebra immediately before the first contact. | Reference, Remote |
| Inlet timing and prediction from finite histories | CL-318 | The next two inlet amplitudes determine the clock readings under study. The next four give a quaternion frame with an explicit exterior remainder. For each horizon $m$, two pulses of equal energy give identical four-component readings through $m$ and different charge amplitudes at $m+6$. | Time, Cayley, Frame, Delay |
| Protection of earlier outputs and a bound on recharge | CL-319 | After a matched discharge, the sum of the later stock and the subsequent emission is bounded by the energy of the added tail plus a tolerance. A single exterior vector yields tails of arbitrarily small energy with divergent first inlet moment. The cut may depend on the requested precision. | Prefix, Shield, Tail, Clock, Infinite, Sensitivity, Retention |

### Assumptions of the four extensions

* [Three-input test](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Hamilton.lean#L135). The proof requires an additive map $f$ into a space with an associative operation. It allows a noninjective map. All three inputs use the same offset and a biadditive form $D$ that is nonnegative on the diagonal. At zero input the readout may underestimate the target by at most $e$. At each of the two signed inputs it may overestimate the target by at most $e$. For the incident pulse vector $h$ and the transferred energy $G(t)$ these one-sided bounds imply $G(t)+D(f(h),f(h))\le 2e$. The result applies to additive preparations before any normalization.
* [Phase contrast](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Reference.lean#L149). The [regional equality](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Reference.lean#L57) covers expressions in the selected cone with the stated boundary operations. For $r\ne 0$ and $ut=1$ the contrast remains nonzero for every finite [delay and storage age](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Remote.lean#L84). The observed record moves along the output arm.
* [Inlet timing](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Delay.lean#L53). The counterexample also assumes $r\ne 0$ and $ut=1$. The [spin and Zorn representation](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Frame.lean#L93) concerns the shift of a single pulse from position 0 to position 1. Its scope does not extend to arbitrary time evolution.
* [Exterior tail](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Retention.lean#L138). The added component must preserve the inlet prefix through the end of the waiting period. For fixed $r,u,t,d$ with $ut=1$ the order of quantifiers is $\exists z\,\forall k\,\exists n\,\forall a\,\exists l\,\forall j$. The vector $z$ is fixed before either precision index $k,a$ is chosen. The waiting time $n$ depends only on the first index. The cut $l$ may depend on both. The resulting bound holds for every later step $j$.

The tasks examine different aspects of the same evolution. In particular, `Res17Hamilton` imports `Res17Separation` and `Res17Retention` imports `Res17Neighbourhood`. Rebuilding this version requires those supporting modules. An import alone does not establish which individual theorems occur in a proof term.

### Relation to earlier work

CL-311 already lists `IsometricLimit`, so its projection bound needs no additional target. CL-136 compares two signs. CL-316 adds the zero-input response and bounds the approximation error for the remaining local oscillator energy. CL-312 treats the linear return. CL-317 addresses the second output at the selected nonlinear contact. CL-303 covers storage lag and signed clock response. CL-318 tests whether a finite inlet history determines the later discharge. CL-305 and CL-315 address omitted components and control of cuts. CL-319 relates the protected output after discharge to the remaining budget of the radiative bank. The bound supplies no mechanism for positive recharge.

## K4 · Why the two bounds differ

The common weight is $Q=w=\mathrm{cl104Beta}(b)^2>0$. In `Res17Neighbourhood.lean` the local notation `Q` denotes the loaded preparation. That file writes the weight as `w`.

For the same upper bound $M$ on total energy, the definitions of [`capacity`](https://github.com/antaris82/CNNA-Research/blob/d944735b7f02ec562bf75d074a3ae493f1c2b6ae/knowledge/reports/PAPER_E/omega_reservoir/Nachtrag/LiveStability.lean#L117) and [`cap` and `envelope`](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Neighbourhood.lean#L91-L92) give

$$
C=\operatorname{capacity}=\operatorname{cap}=6Q+(16Q+64)M^2,
\qquad
B=\operatorname{envelope}=2C+4Q+Q^2>2C.
$$

The left-hand side has the same factor $2Q$ in [`relative_stability`](https://github.com/antaris82/CNNA-Research/blob/d944735b7f02ec562bf75d074a3ae493f1c2b6ae/knowledge/reports/PAPER_E/omega_reservoir/Nachtrag/LiveStability.lean#L164) and [`all_times`](https://github.com/antaris82/CNNA-Research/blob/4bc1c2b6dd9e7c6cc52a0d6d2bf450573fd42a35/knowledge/reports/PAPER_E/omega_reservoir/Res17Neighbourhood.lean#L137). The CL-313 addendum uses $C$ as its final constant. Review 17 uses $C$ as an intermediate bound and $B$ as the final constant. The difference comes from how the two proofs account for the initial perturbation $v$. Review 17 bounds the initial potential by $(4Q+Q^2)E(v)$ and the inlet contribution by $2E(v)$. In the addendum, [`joint_input_bound`](https://github.com/antaris82/CNNA-Research/blob/d944735b7f02ec562bf75d074a3ae493f1c2b6ae/knowledge/reports/PAPER_E/omega_reservoir/Nachtrag/RelativeInput.lean#L119) bounds the initial active energy and the subsequent input together by $X_0+D_n\le E(v)$.

For $E(v)>0$ the right-hand side in Review 17 is therefore more than twice that of the addendum. For $E(v)=0$ both vanish. Optimality of the smaller constant remains open. Both results assume the chosen coupling and apply to the full initial state, including all modes that arrive later.
