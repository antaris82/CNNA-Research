# CL-178 · Can one autonomous step reproduce acquisition and return?

**Paper E, native research draft.** [Lean source](NativeAutonomousSpliceDraft.lean) · [Capture and persistent correlation](../identity/README.md) · [Closed return](../loop/README.md). Paper F can cite the two-input obstruction below when specifying the sampling protocol. This proposal still needs independent adoption and verification.

## Claim and domain

Consider any common native Haar completion with a valid pair of ports and any native coefficient index $b$. Write $U$ for the shared bank mode, $W_j$ for the first inlet ladder and $X_j$ for the first outlet ladder. The supplied protocol uses the CL-104 forward step $H$ three times and subsequently the CL-159 return $T$. The source family consists of the packets $xU+yW_0+tW_1$ with $x,y,t$ in the native `TreeR QStar`. CL-168 proves that both output projections vanish on this family.

The obstruction already holds on two necessary transitions of the protocol. Set $Z=H^3 W_1$. No map $S$ on this same carrier preserves all pairings and satisfies both $SU=HU$ and $SZ=TZ$. This rules out a time-independent pairing-preserving map reproducing the full state sequence on the entire source family. Even the two unit preparations $U$ and $W_1$ suffice. No assumption of linearity, surjectivity or membership in a particular catalogue of words is needed.

## Cross-pairing test

Let $a=\mathrm{cl104A}(b)>0$, $q=\mathrm{cl104Beta}(b)\ne 0$ with $a^2+q^2=1$. The argument uses the signed coefficient $q$. By `cl104_step_u`, $HU=aU+qX_1$. The capture of $W_1$ has bank and first output coordinates $(-q,a)$, with the second contact slot empty. Thus $\langle U,Z\rangle=-q$. Applying the closed return gives bank and first-output coordinates $(-2a^2q,a^2-q^2)$ by `round_reads`. The two required images have the difference

$$
\langle HU,TZ\rangle - \langle U,Z\rangle
= -2a^3q + q(a^2-q^2) + q
= 2a^2 q(1-a) \ne 0.
$$

Indeed $a=1$ would force $q^2=0$. Each of the two prescriptions preserves pairings when applied in isolation. Their required actions on this pair are incompatible with any one pairing-preserving step. This test compares the full states reached at two different protocol stages and uses the requirement that the same map acts at every stage.

## Formal endpoints and use in Paper F

The namespace is `CNNA.AutonomousSplice`. The named results are `delayed_capture`, `cross_defect`, `defect_nonzero`, `no_pair_preserving_splice` and `no_common_step`. The latter quantifies over source inputs and their three-contact captures. Reproducing the first three forward transitions and then the return forces those two input conditions. The stronger two-transition obstruction is the preceding theorem.

A consumer needs only this result. The CL-168 change from the acquisition word to the return word requires some additional mechanism under the stated assumptions. The result leaves open a larger state space containing a clock or controller, one selected trajectory, equality only of measured outputs, or a different acquisition protocol. It supplies no choice of detector event, probability law or proof that such additional mechanisms exist.

## Reproduction

The native dependency graph starts from `NativeSourceRecordBirthDraft`. The proof reuses its capture laws and the integrated CL-104 step. The search covered the earlier E/F proposals through CL-171, current canonical obligations on `fcfa0ab` and native source names and terms for a common step, autonomous switching and pairing defects. CL-153 concerns pointwise selection between sibling reflections. CL-168 excludes creation of old tail reads by the specified return alone. The present test concerns any single pairing-preserving map reproducing the indicated acquisition and return transitions.

Run from the repository root with the pinned native dependencies already built. Use a fresh external output directory.

```sh
f=knowledge/reports/PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/autonomy
lake env python3 -B "$f/replay/replay.py" "$(mktemp -d)/run"
```

[Source hashes and replay status](replay/status.json) cover the ten isolated drafts in import order and the native dependency digest. The driver rebuilds the isolated modules, invokes LeanChecker on each, runs [exact arithmetic controls](replay/gram_controls.py), and evaluates the [separate audit](replay/Audit.lean.txt) for every new constant including generated declarations. [Axiom census](replay/axioms.json) · [Control log](replay/gram_controls.log). The 128 rational arity checks use coordinate pairs for expressions in $q$ reduced using $q^2=1-a^2$. They supplement the formal argument. No package outside the native source tree is required by the draft.
