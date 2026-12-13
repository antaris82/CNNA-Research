module

public import LocalStar.FormClosedness
public import LocalStar.ScalarApprox

@[expose] public section

/-!
# Task 08 — §C. From scalar located choice to completeness of the existing completions

Task 07 proved `CompComplete (l2Form b) → TreeR.UnrestrictedCompleteness QStar`.  The converse
is **not** proved here.  What is proved is a transfer from the *scalar selection principle*
(not from scalar completeness):

* `compSeqApprox_of_locatedChoice`: `LocatedChoice QStar` together with a **dense code family**
  (`DenseCodes Q`: an explicit sequence `e : TreeN → FinPot b` such that every finitely
  supported potential is `Q`-approximated by some `e m`) gives the Task 07 principle
  `CompSeqApprox Q`, hence `CompComplete Q` (`compComplete_of_locatedChoice`).  The selection
  is done by the same terminating search as in `ScalarApprox`: one bit per code decides the
  located comparison `cdist2 (f i) (embed (e m)) ≶ thresholds`.
* Consequences for the existing spaces, under `LocatedChoice QStar` and
  `DenseCodes (l2Form b)`: completeness of `L2C b`, of the form domain (`FormClosed b`, every
  `b`) and of the energy completion for `b ≥ 2` (existing coercivity, `he_complete_iff_l2`).
  Nothing is claimed for the energy completion at `b = 1`.
* Combined with Task 07: under `DenseCodes (l2Form b)`,
  `CompComplete (l2Form b) ↔ …` is sandwiched as
  `LocatedChoice QStar → CompComplete (l2Form b) → TreeR.UnrestrictedCompleteness QStar`.

`DenseCodes` is a choice-free countability statement about finitely supported potentials with
`QStar` values; it is stated as an explicit hypothesis and discharged in `L2Codes` for `l2Form`.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace Energy

open Scalar

variable {b : TreeN}

/-- **Dense code family** for a form: an explicit sequence of finitely supported potentials that
`Q`-approximates every finitely supported potential (a `Prop`; existence of the sequence). -/
def DenseCodes (Q : PosForm b) : Prop :=
  ∃ e : TreeN → FinPot b, ∀ (u : FinPot b) (k : TreeN), ∃ m, Q.sq (u.sub (e m)) ≤ eps k * eps k

theorem epsq_succ_lt (i : TreeN) : epsq (succ i) < epsq i := by
  unfold epsq
  exact TOField.lt_of_le_of_lt
    (TOField.mul_le_mul_of_nonneg_left (eps_nonneg _) (eps_succ_le i))
    (TOField.mul_lt_mul_of_pos_right (eps_pos i) (eps_succ_lt i))

section Mechanism

variable {Q : PosForm b} (e : TreeN → FinPot b) (f : TreeN → Comp Q)

/-- The completed squared distance between the real of code `m` and its candidate. -/
def codeDist (m : TreeN) : TreeRStar := cdist2 (f (pairDec m).1) (embed Q (e (pairDec m).2))

/-- Lower threshold `epsq (i+1)` of code `m`. -/
def codeLo (m : TreeN) : QStar := epsq (succ (pairDec m).1)

/-- Upper threshold `epsq i` of code `m`. -/
def codeHi (m : TreeN) : QStar := epsq (pairDec m).1

/-- Acceptance test for code `m` at index `i`. -/
def codeGood (bt : TreeN → Bool) (i m : TreeN) : Bool :=
  match bt m with
  | false => fstIs i m
  | true => false

theorem codeGood_spec {bt : TreeN → Bool} {i m : TreeN} (h : codeGood bt i m = true) :
    bt m = false ∧ (pairDec m).1 = i := by
  unfold codeGood at h
  revert h
  cases bt m <;> intro h
  · exact ⟨rfl, fstIs_spec h⟩
  · cases h

variable {e f}

theorem exists_codeGood (he : ∀ (u : FinPot b) (k : TreeN), ∃ m, Q.sq (u.sub (e m)) ≤ eps k * eps k)
    {bt : TreeN → Bool}
    (hb : ∀ m, (bt m = true → ofQ (codeLo m) < codeDist e f m) ∧
      (bt m = false → codeDist e f m < ofQ (codeHi m)))
    (i : TreeN) : ∃ m, codeGood bt i m = true := by
  obtain ⟨u, hu⟩ := exists_approx (f i) (succ (succ i))
  obtain ⟨m0, hm0⟩ := he u (succ (succ i))
  obtain ⟨m, hm⟩ := pairDec_surj i m0
  have hi : (pairDec m).1 = i := by rw [hm]
  have hd : codeDist e f m = cdist2 (f i) (embed Q (e m0)) := by
    unfold codeDist
    rw [hm]
  have h2 : cdist2 (embed Q u) (embed Q (e m0)) ≤ ofQ (epsq (succ (succ i))) := by
    rw [cdist2_embed]
    exact ofQ_le_ofQ hm0
  have hclose : cdist2 (f i) (embed Q (e m0)) ≤ ofQ (epsq (succ i)) := cdist2_tri_eps hu h2
  refine ⟨m, ?_⟩
  unfold codeGood
  cases hbm : bt m with
  | false => exact fstIs_of_eq hi
  | true =>
    have h := (hb m).1 hbm
    have hlo : codeLo m = epsq (succ i) := by unfold codeLo; rw [hi]
    rw [hd, hlo] at h
    exact absurd h (TreeR.not_lt_of_le hclose)

end Mechanism

/-- **Located choice and a dense code family give pointwise approximants in the completion.** -/
theorem compSeqApprox_of_locatedChoice {Q : PosForm b} (hL : LocatedChoice QStar)
    (hD : DenseCodes Q) : CompSeqApprox Q := by
  obtain ⟨e, he⟩ := hD
  intro f
  obtain ⟨bt, hb⟩ := hL (codeDist e f) codeLo codeHi (fun m => epsq_succ_lt _)
  have ex := exists_codeGood he hb
  refine ⟨fun i => e (pairDec (searchFirst (codeGood bt i) (ex i))).2, fun i => ?_⟩
  obtain ⟨h1, hi⟩ := codeGood_spec (searchFirst_spec (codeGood bt i) (ex i))
  have u := (hb _).2 h1
  have hd : codeDist e f (searchFirst (codeGood bt i) (ex i)) =
      cdist2 (f i) (embed Q (e (pairDec (searchFirst (codeGood bt i) (ex i))).2)) := by
    unfold codeDist
    rw [hi]
  have hh : codeHi (searchFirst (codeGood bt i) (ex i)) = epsq i := by unfold codeHi; rw [hi]
  rw [hd, hh] at u
  exact TreeR.le_of_lt u

/-- **Completeness of the completion from scalar located choice and dense codes.** -/
theorem compComplete_of_locatedChoice {Q : PosForm b} (hL : LocatedChoice QStar)
    (hD : DenseCodes Q) : CompComplete Q :=
  completeMod_iff_complete.1 (complete_of_approx (approx_of_seqApprox
    (compSeqApprox_of_locatedChoice hL hD)))

theorem compComplete_of_binaryChoice {Q : PosForm b} (hB : BinaryChoice) (hD : DenseCodes Q) :
    CompComplete Q :=
  compComplete_of_locatedChoice (locatedChoice_of_binaryChoice hB) hD

/-! ## The existing spaces -/

/-- `ℓ²` completion. -/
theorem l2_complete_of_locatedChoice (hL : LocatedChoice QStar) (hD : DenseCodes (l2Form b)) :
    CompComplete (l2Form b) :=
  compComplete_of_locatedChoice hL hD

/-- Form domain (every `b`), i.e. closedness of the energy form in the form norm. -/
theorem formClosed_of_locatedChoice (hL : LocatedChoice QStar) (hD : DenseCodes (l2Form b)) :
    FormClosed b :=
  (formClosed_iff_l2 b).2 (l2_complete_of_locatedChoice hL hD)

/-- Energy completion, only for `b ≥ 2` (existing coercivity). -/
theorem he_complete_of_locatedChoice (hb : PathLT TreeN.one b) (hL : LocatedChoice QStar)
    (hD : DenseCodes (l2Form b)) : CompComplete (energyForm b) :=
  (he_complete_iff_l2 hb).2 (l2_complete_of_locatedChoice hL hD)

/-- Sandwich: under dense codes, scalar located choice ⟹ `ℓ²` completeness ⟹ scalar
completeness. -/
theorem l2_sandwich (hD : DenseCodes (l2Form b)) :
    (LocatedChoice QStar → CompComplete (l2Form b)) ∧
      (CompComplete (l2Form b) → TreeR.UnrestrictedCompleteness QStar) :=
  ⟨fun hL => l2_complete_of_locatedChoice hL hD, l2_scalar b⟩

end Energy

end LocalStar

end
