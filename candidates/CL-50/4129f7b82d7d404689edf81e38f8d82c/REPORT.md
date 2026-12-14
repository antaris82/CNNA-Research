# CL-50 / P58: actual holding shell and absorbing flag

## Statement and scope

Claim `4129f7b82d7d404689edf81e38f8d82c`, reserved source commit `2e0e08325f7394e3ce48437ae17525fca0a00dcb`, Lean 4.35.0. For every anchoring `g : OmegaNode TreeN.zero`, every `z : TreeZ` and every vector of the native named energy completion anchored at `g`, set $P_0=P_{z+1}$ and $P_1=P_{z+2}$, the actual binary spine cut projections, and $K=P_0-P_1$. The step $L=T W$ is the existing five native reflections followed by the forward spine shift, with $W$ built on the binary cut at $z$ and its mixed six-child cut at $z+2$. Both $P_0$ and $P_1$ ranges are invariant. Write $h$ for the unit binary root mode at $z+1$, in the same anchored completion. For every $P_0x=x$,

$$
K L x=\tfrac45\langle x,h\rangle h.
$$

Thus $A=K L|_{\operatorname{ran} K}=(4/5)E_h$ on the **full completed shell**, not only the two-mode witness plane. The proof is native. The complex trace-class bridge below is analytical and conditional on a compatible complex Hilbert realization of these same operators and modes, not a Lean theorem about a complex trace-class space.

## Reuse and dependencies

P58 and `knowledge/reports/MEASUREMENT_REVIEW.md` track the exact full-shell bridge as missing. `Phase3_0140.GlobalHolding` supplies rebase covariance, the root-mode shift and the two-mode relation; `Phase3_0141.HoldingInvariance` supplies the two invariant cuts for this exact step. `Phase3_0104.RecordReturn` supplies pairing-preservation and the involution of the five reflections; `Phase3_0139.PlaneSaturation.p3er_witness_forward` supplies its action on the root mode at $z$. `Phase3_0103.BinaryBlockReadout` supplies totality and distinct-mode orthogonality on the completed binary cut, and `Phase3_0107.ModeLadder` identifies the next root mode by reanchoring. `Phase3_0132.ForwardBoundary.p3ej_forward_side_disjoint` applies to the actual mixed cut as well as binary cuts. `Phase3_0119.SelectionTransport` supplies pairing, scaling and cut covariance; `Phase3_0133.CaptureKernel` supplies the existing finite-iterate recursion and invariant/pairing orbit facts. No native endpoint in those chains identifies the full compressed operator by itself. The 0145/0148 converter is a different step and is not used.

## Derivation and countercheck

Pull the output shell back by one transport to $P_z-P_{z+1}$. Test the pulled-back compressed vector against the total family of binary modes at $z$, moving the shell projection and the five-reflection involution across the energy pairing. For the empty word, the exact two-mode identity contributes $(4/5)\langle x,h\rangle$; its other term is paired with the root at $z$, which is orthogonal to $P_0x=x$. For nonempty words in the first spine child, the pulled-back shell projection kills the test mode. Every other nonempty word lies in a side cone rooted at $z$, so its mode is fixed by the binary base projection and killed by the mixed deep projection. The five reflections negate it, and its pairing with $x$ is zero, since the binary cut at $z+1$ kills it. These cases exhaust the total family, which proves the equality in the named completion before forward transport. Rebasing shows it for arbitrary $g$.

The native theorem `p58_shell_autonomous_orbit` gives $K L^n x=A^n Kx$ for all finite lengths, including $n=0$. `p58_shell_bank_balance` gives the exact conservation law $E(P_1L^n x)+E(KL^n x)=E(x)$. The two energy endpoints give $E(KLx)=(16/25)|\langle x,h\rangle|^2$ and the ratio $16/25$ at each subsequent step. The initial shell energy need not decay by this ratio at the first step: its $h^\perp$ component leaves immediately. Outside $P_0$ there is actual incoming forcing: `p3et_spine_incoming` sends the root mode at $z$ (initially outside $P_0$) to a vector with shell coefficient $-3/5$. The rational comparator checks an independent isometric shift model with both absorbing lanes, a shell mode orthogonal to $h$, a nonzero initial bank and incoming forcing. It is not a substitute for the native source proof.

**Classical state channel.** In a compatible complex Hilbert realization, let $\rho$ be positive trace class supported in $P_0$, $\sigma=K\rho K|_{\operatorname{ran}K}$ and $p=\operatorname{Tr}(P_1\rho P_1)$. Because $KLP_1=0$, one has $KL|_{P_0}=AK|_{P_0}$; hence the shell block is $A\sigma A^*$ even if $\rho$ initially has cross terms. Total trace is unchanged under the isometry $L$, and the state stays in $P_0$; the complementary trace is exactly the original flag plus the lost shell trace. The resulting linear map on the trace-class direct sum is

$$
(\sigma,p)\longmapsto
 (A\sigma A^*,\,p+\operatorname{Tr}(D^{1/2}\sigma D^{1/2})),
 \qquad D=I-A^*A=I-\tfrac{16}{25}E_h .
$$

Here $D^{1/2}=I-E_h+(3/5)E_h$, explicitly. For any positive matrix $[\sigma_{ij}]$ on the shell tensored with a finite auxiliary space, applying $A\otimes I$ in the first block preserves positivity. The scalar output matrix from $D^{1/2}$ is positive: on each auxiliary test vector $v$, its quadratic form is the trace of the positive contraction of $[\sigma_{ij}]$ against $D^{1/2}\otimes v$, namely $\operatorname{Tr}(D^{1/2}(I\otimes v^*)[\sigma_{ij}](I\otimes v)D^{1/2})\ge0$. Adding the positive initial flag block preserves positivity. This checks every finite matrix amplification, even for an infinite-dimensional shell, and trace cyclicity gives trace preservation. For normalized $h$ the flag is $1-(16/25)^n$; for arbitrary shell data the survival weight at $n\ge1$ is $(16/25)^n\langle h,\sigma h\rangle$. There is no repeated physical intervention in this calculation.

## Primary sources

Man-Duen Choi, “Completely positive linear maps on complex matrices,” *Linear Algebra and its Applications* **10** (1975), 285–290, [doi:10.1016/0024-3795(75)90075-0](https://doi.org/10.1016/0024-3795(75)90075-0). Original, p. 286, Theorem 1: the finite complex matrix characterization includes the sufficient operator-sum direction for complete positivity. The comparison above uses that same positivity argument, but checks finite amplifications on a possibly infinite-dimensional shell directly. The finite matrix theorem does not prove the CNNA shell identity or identify its Hilbert realization. The local historical scattering analogy was not used as a proof or basis for a novelty claim.

## Implementation and build evidence

`HoldingShell.lean` is standalone and imports only the registered `Phase3_0141.HoldingInvariance` and `Phase3_0132.ForwardBoundary` targets. The native public entry points are `p58Shell`, `p58Step`, `p58_full_shell_rank_one`, `p58_shell_root_fixed`, `p58_shell_root_unit`, `p58_step_pair`, `p58_shell_invariant_outer`, `p58_invariant_downstream`, `p58_shell_no_return`, `p58_shell_one_step`, `p58_shell_autonomous_orbit`, `p58_shell_bank_balance`, `p58_shell_first_energy`, `p58_shell_retained_energy_ratio`, `p58_shell_self_adjoint`, `p58_shell_downstream_zero` and `p58_shell_idempotent`. The sixteen-over-twenty-five factor is the square of the existing native constant `TreeR.ofQ p3bhSinQ` (four times inverse five). `build.log` records the targeted build and standalone replay against the detached reservation baseline; `axioms.log` records all seventeen public probes. `exact_control.py` reproduces 6,250 exact vector/horizon pairs and three endpoint controls. No production module or target was changed, and no full production build is asserted.

## Result and remaining obligations

Candidate resolves the native full-shell and finite-iteration duty and binds the separate analytical CP/trace result to the native symbols. No new blocking child was identified. A compatible complex Hilbert trace-class realization remains an explicit premise of the comparison, not a result of this candidate. This is restricted autonomy for specified preparations, not an unrestricted cut dynamics, tensor partial trace, destruction of global information, physical event or counting law. Independent review, integration and host verification remain pending.

## Integration and paper placement

After independent review, place the native module after HoldingInvariance in the P58 measurement/Response thread, using the existing canonical toolchain and registered integration path. Update P58 with the exact native endpoints and separate analytically conditional comparison. Do not lift the analytical result to native status or the conditional state channel to a detector event mechanism.
