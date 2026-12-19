# A protected reference consumes record capacity

[Native Lean draft](ReferenceRecordDraft.lean) · [Exact rational check](event_check.py)

**Status.** Native finite results on the named Ω energy completion and the actual joined $2\to3\to9$ response carrier. These are deductions about reference preservation and orthogonal full-carrier records, not proofs of an intrinsic physical clock or a measurement postulate. They extend the [mutual-read construction](../coupling/MUTUAL.md) and its four preparations. No clock rate, detector or stochastic law is added.

## Exact reference fraction from the native construction

Fix any admitted binary child of any base. Use the actual reference $z$, packet $R=\mathrm{Interleave.lost}$, and reverse-read residual $Q=\mathrm{ReverseRead.lost}$. Denote the energy pairing by $B$, energy by $E(x)=B(x,x)$, and the four preparations by $x_{ab}=z+(2a-1)R+(2b-1)Q$. The three directions are mutually orthogonal:

* $B(z,R)=0$ is the native Interleave theorem. $B(z,Q)=B(R,Q)=0$ follows from the opposite eigenvalues of the self-adjoint upper triple: it fixes $z,R$ and negates $Q$ (`fixed_orth`).
* $E(z)=1$ is the existing unit reference theorem. The packet $R$ is rebased from three orthogonal finite child responses at the $3\to9$ resonance. Each has energy $c=(2/9)(6/8)=1/6$ from its exact $\mathrm{StarCompression.one\_column}$ and unit evaluation, and distinct child cuts have zero pair (`branch_energy`, `branch_orth`, `packet_energy`). The exact resonance and gain identity give $3c=1/2$ (`packet_twice`).
* $Q$ is the actual reflection at the shared cut of the upper $2\to3$ star projection of the native unit evaluation. Reflection preserves energy, and the full-column formula gives $E(Q)=\mathrm{gain}(2,3)=1/4$ (`residual_energy`).

Thus the native draft proves $E(x_{ab})=1+1/2+1/4=7/4$ and $B(z,x_{ab})=1$ (`prep_ref`, `prep_exact`). Unlike a rescaled synthetic mode, the coefficient here comes from the fixed definitions and exact finite resonances. The fraction $E(z)/E(x_{ab})=4/7$ is nevertheless a property of **these preparations**; the construction has not established that they are privileged physical preparations, or that all physical preparations use this fraction.

## Arbitrarily chosen histories cannot give orthogonal records on this carrier

Use the native upper turn $W_0$, lower turn $W_1$, and old-child third write $W_2=\mathrm{ThirdWrite.write}$. The first two leave the $z$-pairing intact; the third changes its sign. Each is an isometry. The Lean draft proves for **every** finite list $L$ of these turns and every input $x$ with $B(z,x)=\pm1$:

$$E(\mathrm{run}_L(x))=E(x),\qquad B(z,\mathrm{run}_L(x))\in\{1,-1\}.$$

(`run_energy`, `run_ref`; the sign is not fixed and no complex-phase orientation follows.) No assumption of identical lists, alternation, periodicity, or history-independent choice is needed.

The elementary nonnegative-energy identity on the same carrier gives, for any $u,v$ with $B(z,z)=B(z,u)=B(z,v)=1$,

$$0\le E(u+v-2z)=E(u)+E(v)+2B(u,v)-4.$$

This inequality itself is kernel checked (`bound_gap`). Independent sign alignment of both inputs preserves their energies and any orthogonality. Consequently, if $E(u)+E(v)<4$, the two vectors cannot be orthogonal while both retain unsigned reference pairing 1 (`signed_bound`, `no_pair`). In particular, for **all** $a,b,c,d\in\{0,1\}$ and independently chosen lists $L,M$,

$$B(\mathrm{run}_L(x_{ab}),\mathrm{run}_M(x_{cd}))\ne0.$$

This is the kernel-checked native theorem `prep_protected_no_pair`. The conclusion also applies when a classical feedback policy chooses these lists separately for each input: its possible endpoints are among the quantified lists. It does **not** constrain protocols that use additional nonlinear state updates, other moves, or ancillary degrees of freedom outside this specification.

Quantitatively (direct analytical corollary of `bound_gap` and `prep_exact`), sign-aligned endpoints have $B(u,v)\ge1/4$. Unit-normalization therefore leaves overlap magnitude at least $1/7$. The constant is sharp already for $x_{00},x_{11}$, whose residuals are opposite. For any compatible complex realization in which $B$ is the real part of the positive Hermitian pairing, this gives a lower bound on the magnitude of the normalized Hermitian overlap as well, regardless of which such complex structure is used. It does not construct such a common complex realization or prove its compatibility with the native moves.

## Old reference and newly protected sibling are distinct

The reference in this draft is the earlier `JoinedStar.z`, not the newly constructed passive sibling $r$ in [RELATIVE_RECORD.md](RELATIVE_RECORD.md). The latter is a unit reference orthogonal to $z$ and invariant under the specified three-site words. The two orthogonal record directions $r\pm z$ there have energy $2$ and reference pairing $B(r,r\pm z)=1$. They sit exactly at the sharp threshold of the present budget inequality: there is no contradiction with the obstruction at energy $7/4$ of the earlier four preparations. This supplies a native positive control for orthogonal sign labels, with a different reference and different preparation. Neither the placement of these particular preparation energies nor the stopping of writes is intrinsically selected. The passive sibling also has its own exclusion condition (no active turns at that site). The general budget lemma applies to any unit line, but the list-invariance proof specialized here uses the earlier $z$ and the three fixed turns.

## The physical consequence and the falsifying case

For mutually exclusive *perfectly distinguishable pure full-carrier records* one requires orthogonal output rays in a positive Hilbert realization. The theorem prevents that encoding if both records preserve the large native reference on this same carrier. It does not prevent nonorthogonal signed reads, distinguishable classical records external to this carrier, orthogonal components of a single state, or an orthogonal-record construction with a weaker reference budget. In particular the two mutual preview tests can distinguish these four preparations algebraically because they evaluate specified response amplitudes; this is not proof of deterministic single-shot discrimination of those nonorthogonal pure preparations.

Analytically, in any positive Hilbert realization with a unit reference, a family of orthonormal records $e_j$ obeys $\sum_j |\langle z,e_j\rangle|^2\le1$. For two normalized records each preserving the original real projection fraction $4/7$, the sum would exceed one. To make orthogonality possible at the unchanged norm squared $7/4$, at least one of the two squared real reference pairings must drop from $1$ to at most $7/8$. The threshold matters: with norm squared exactly $2$, the states $z+w,z-w$ for a unit $w\perp z$ are orthogonal and each has reference pairing $1$. Thus this is a sharp trade-off, not a general impossibility of coexistence of references and records. An extension in which the reference is an independent tensor-factor state is another way out; the reference fraction used here is specifically a **linear projection onto one line on the full carrier**, not a reduced-state invariant.

On one fixed common Hilbert completion and a fixed reference line, the inequality passes to strong limits of independently selected histories by continuity. In fact weakly convergent endpoints also retain their pairing with $z$ in the limit (the binary sign sequence must eventually be constant) and have energy at most $7/4$ by lower semicontinuity of the norm, giving the same obstruction. This is a conditional Hilbert-space argument, not a formal CNNA proof of a refinement embedding, a global common completion for all varying views, or a strong/weak continuum limit. If the reference itself changes under refinement, the premise must be re-established.

## Clock versus event

The shared line is protected; it cannot encode elapsed continuous duration on its own. Its only known scalar changes for these turns are $+1,-1$. The existing coherent probes access a sign or relative comparison by including a reference and an additional response component. A clock still needs a nontrivial, stable relative trajectory with an intrinsic normalization, refinement compatibility, a generator on the same observable algebra and a positive-energy/Lorentz-covariant continuum interpretation. Preserving unsigned reference alone is insufficient. Neither the finite reversibility nor state-dependent selection of response words supplies unique events, Born weights, a detector coupling, or a physical time calibration. Distinguish the simultaneous-feedback merger demonstrated in `MUTUAL.md` from an internally derived selection rule: its chosen preview law is additional, and preserving the reference remains compatible with indistinguishability of all endpoints by perfect pure-record discrimination.

The focused next test is a native coupling that either transfers the record into an independent factor while preserving the reference, or lowers the reference fraction below the record-budget threshold without externally chosen projection/renormalization. It must preserve normalization and refinement coherence and explain how a single recorded outcome and its weights follow. This consolidates the reference, detector, and global dynamics proof obligations without silently assuming a classical record or an autonomous scheduler.

## Checks

`ReferenceRecordDraft.lean` compiled under the repository's Lean 4.35.0 toolchain using the native draft dependencies; `leanchecker -v ReferenceRecordDraft` replayed the module. All seven checked declarations (including `bound_gap`, `run_ref`, `prep_exact`, `prep_protected_no_pair`) use only `propext`, `Quot.sound` among axioms. The rational control independently reused the existing eight-dimensional joined-star Gram model; it used the third-write action only on the prepared states, as proved natively, and both actual single-turn control matrices up to depth five from those seeds. It checked 392 distinct visited endpoints and 38,416 aligned endpoint pairs, with exact minimum overlap $1/4$. It is a finite check of the formulas and sharpness, not a verification of arbitrary lists (the native theorem supplies that) or of all Ω refinement levels. The quantitative overlap gap, complex interpretation, general Bessel bound, and limit remarks are analytic consequences, not separate kernel-checked statements here.
