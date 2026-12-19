# Persistent response correlation with an open active complement (Paper E/F)

**Scope.** Native research proposals CL-167–171, continuing CL-159–166 ([closed return](../loop/README.md), [regional rotation](../sector/README.md)). The two drafts concern the *same* first outlet of the actual paired CL-104 construction in `NativeO6ConcurrentDraft`, not an identification of the previous different stored-controller and binary oscillator sites. They distinguish stability of a response correlation from preservation of its entire spatial cut. No result here is an independently accepted candidate, an implementation of a primitive detector click, or a release.

## 1. Stable and active modes of the same outlet

Use the previous actual closed word $T=F_BF_AL_A^{-1}$, with native coefficients $a=\mathrm{cl104A}(b)>0$, $q=\mathrm{cl104Beta}(b)\ne0$, $a^2+q^2=1$. The first outlet ladder is $X_j$, the competing outlet is $Y_j$, and their shared bank is $U$. The first outlet cone is $C$.

[NativePersistentRecordFeedbackDraft.lean](NativePersistentRecordFeedbackDraft.lean) proves from the preexisting actual lateral arrows, CL-104 contact law and second-contact cross read that, for every full state,

$$\langle X_{j+2},Tz\rangle=\langle X_{j+2},z\rangle,\qquad TX_{j+2}=X_{j+2}.$$

This does not hold for the youngest stored mode $X_1$. Its actual return yields

$$\langle Y_1,TX_1\rangle=-q^2\ne0.$$

$X_1$ is inside $C$, but $TX_1$ is not. Thus the whole storage region is **not** invariant, while older modes inside that very same region are exact invariants. This differs from CL-166, whose entire protected region commuted with the return word.

A concrete nontrivial persistent, relative-phase-sensitive observable is

$$I(z)=\langle X_2,z\rangle\langle X_3,z\rangle.$$

It is invariant under every repetition of $T$, including for full states with other occupied modes, and is unchanged by the global sign transformation $z\mapsto-z$. This is a signed correlation of two native reads, not a postulated Boolean response label or a probability. It need not agree with the energy of the output cut.

In particular the actual supported joint packet $z=xX_2+yX_3+rX_1$ has $I(T^nz)=xy$ for every native $n$, while its first competing read is $-rq^2$. Editing $X_1$ changes the competitor without changing any future $I$; editing an older mode $X_{j+2}$ leaves the competing read unchanged. This is obtained from the same existing word at all return epochs, not a switch based on $I$.

## 2. A source preparation with empty output regions

[NativeSourceRecordBirthDraft.lean](NativeSourceRecordBirthDraft.lean) removes the objection that the two persistent coordinates were merely inserted as disconnected memory spectators. Prepare one coherent field packet on the shared bank and the first inlet ladder,

$$z_0=xU+yW_0+tW_1.$$

Both output-cut projections are exactly zero initially (not merely zero on selected read channels), and the quadratic energy is $x^2+y^2+t^2$ by the actual orthogonal Gram relations. No normalization, conserved indivisible particle resource or unique event is assumed. The three symbols are native amplitudes of one prepared field; the existence of one physical electron has **not** been derived.

Let $F_A$ denote the actual forward CL-104 contact and set $z_c=F_A^3 z_0$. With $m=a^2x-qy$, the native transport and contact equations give

$$
\begin{aligned}
\langle U,z_c\rangle&=am-qt,\\
\langle X_1,z_c\rangle&=qm+at,\\
\langle X_2,z_c\rangle&=qax+ay,\\
\langle X_3,z_c\rangle&=qx.
\end{aligned}
$$

The second inlet ladder and its age-zero slot remain empty. All these formulas are for the existing native contacts, with no resetting. Subsequent use of the fixed word $T$ now preserves the actually generated observable

$$I(T^n z_c)=(qax+ay)(qx),\qquad n\in\mathrm{TreeN}.$$

This experiment specifies the chronological composition $F_A^3$ followed by repetitions of $T$. It is a choice of preparation/readback protocol, not an emergently chosen gate or evidence that a record changes the operator. Crucially, if the repeated return word $T$ is applied from the beginning with blank tail reads, every tail read stays blank. One must not hide a memory-birth rule in the introduction of the inverse route.

## 3. Same energy, different stable identity; same identity, different competitor

For $x=1$ and the matched inlet phases $y=\pm 2q$, with the same $t$, the initial and captured energies coincide. The actual generated correlation is

$$I_+=3aq^2>0,\qquad I_-=-aq^2<0.$$

This sign distinction survives arbitrarily many returns and does not merely reproduce the equal initial quadratic energies or global sign. These are phase-encoded distinctions in memory, not already the identities of two exclusive detector clicks.

Conversely, fix $x,y$ and compare last inlet amplitudes $t$ and $-t$. The source energies coincide, as do the captured energies and all subsequent persistent labels. The difference of the next competing reads is

$$\langle Y_1,Tz_c(t)\rangle-\langle Y_1,Tz_c(-t)\rangle=-4aq^2t.$$

It is nonzero for every $t\ne0$. The source variation also changes the remaining bank, so this is not by itself a controlled edit of the stored mode only; Section 1 supplies that separate controlled native test. The negative control `label_not_sufficient` rules out any function of $I$ alone representing the next competing read over this entire source family. The invariant correlation and the active component can co-exist, but the correlation itself does not control the active feedback.

A general conditional result strengthens the boundary. If $T$ is pairing-preserving and a normalized linear read $\langle l,Tz\rangle=\langle l,z\rangle$ is invariant for **all** full states, then $Tl=l$ by the previously established Pythagorean unit-axis theorem. With linearity, edits along $l$ cannot affect an orthogonal subsequent read. This does not rule out general nonlinear labels or different native word families; it explains why the exact invariant read alone cannot be the independent cause of exterior feedback.

## 4. A source-generated persistent correlation during an exactly dark competing read

The input family contains the concrete matched phase preparation

$$x=2aq,\quad y=0,\quad t=a^2(a^2-q^2).$$

It is chosen algebraically in the source space, without pre-populating the detector outputs. After three actual forward contacts,

$$\langle U,z_c\rangle=a^2q,\qquad \langle X_1,z_c\rangle=a^3.$$

The generated correlation is nonzero and persistent:

$$I(T^nz_c)=4a^3q^4.$$

The first return has $Y_1$ read zero and $X_1$ read $a^2$. The next return has competing read $-a^2q^2\ne0$, while the correlation remains unchanged. This negative control is important: permanent memory and exact transient suppression can co-exist; permanent suppression does not follow. No state-conditioned interaction was used. Exact zero in a selected coordinate is not a click criterion.

The energy $E_{\rm regen}$ of the regenerated competing coordinate is $a^4q^4$, and the native identity is

$$aI=4E_{\rm regen}.$$

## 5. Native arity limit and the distinct time parameters

Let $P$ denote the arity parameter in CL-104 (called `r249P b` in the source, not a projection symbol in this paragraph). Reuse CL-161 and `native_lambda_converges`, `scaled_beta`, and the exact native $a$ law; the new proof gives $a\to1$ and $q^2\to0$. For any native choice of return epoch $n=n(b)$, the actual tuned family satisfies

$$P^4 I(T^{n(b)}z_c)\longrightarrow 1024,\qquad
P^4 E_{\rm regen}\longrightarrow256,\qquad
I(T^{n(b)}z_c)\longrightarrow0.$$

The scaled limits are expressed with native `TreeR.ConvergesTo` and the existing arity scale $P^2$ (`scaleArity`), not Mathlib. The unscaled correlation therefore becomes small even though it is exactly time-invariant at each fixed arity. These are limits of a specific deliberately tuned family, not a universal detector-size law, nor a claim that the observable has a nonzero macroscopic discrimination margin. Nor is the calibrated arity scale a clock: the preparation's three forward contacts and the two return epochs are different native word counts. The return also contains inverse lateral transport; its internal primitive-step duration or conversion into physical lab time is not derived by this calculation.

## 6. Consequence for Paper E/F

Compared with CL-163–166, a genuine joint carrier in a *noninvariant* output region is now possible, and it can be populated from a source-only preparation. The actual persistent correlation is not sufficient to specify competing fresh responses; the same label can retain different active phases. The feedback originates in the non-retained coordinate, not directly in its exactly invariant linear readouts.

What remains open is an endogenous connection between memory formation and the opening/closing of the transport route, or a nontrivial joint invariant whose different values constrain the future accessible competing routes in a physically derived way. A record-controlled operator, an assumed indivisible resource, or a postulated click predicate would not establish this connection. The result remains compatible with several responses or with one response in a different as-yet-unconstructed event model; it does not derive exclusive event statistics or disprove all possible native event mechanisms.

## 7. Reproduction

From the repository root run `python3 knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/identity/replay/replay.py /absolute/new/build/directory` with the native compiled library on `LEAN_PATH`. The transitive earlier draft dependencies under the dossier and the closed-return subdirectory are rebuilt; the new source axioms are censused including internal constants. Independent exact symbolic quadratic coefficient controls for the finite transport recurrence are tests, not geometric proofs.

Local replay on Lean 4.35.0: 59 new source theorems (20 joint retention and 39 source capture/phase/scale), seven reused draft dependencies and 1,123 distinct native source dependencies. All 221 new declarations, including internals, are within the allowed axiom set `{propext, Quot.sound}` (151 axiom-free; 70 using both). Both native builds and LeanChecker replays pass without warnings. The [status](replay/status.json), [axiom census](replay/axioms.json) and [independent transport controls](replay/source_controls.log) are revision-bound evidence, not independent actor approval.
