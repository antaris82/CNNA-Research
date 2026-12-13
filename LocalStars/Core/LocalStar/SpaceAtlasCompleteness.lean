module

public import TreeAnalysis.LiftingPrinciples

@[expose] public section

/-!
# Task 30 — the completion boundary: explicit representatives versus arbitrary classes

`TreeR K` (in particular `TreeR QStar`) is the quotient of explicit rational Cauchy data `CSeq K`.
A sequence `f : TreeN → TreeR K` of *classes* does not come with representatives; a sequence
`r : TreeN → CSeq K` of *explicit representatives* does.  This module locates exactly where the
difference matters.

**The modulus-adjusted diagonal (§6).**  `repDiag r n := approxAt (r n) n = (r n).seq ((r n).mod n)`.
* `repDiag_close` — `|[r n] − repDiag r n| ≤ eps n` (each representative's own modulus is used);
* `repDiag_isCauchy` / `rcauchy_of_repDiag` — **without any modulus or selection principle**, the
  class sequence `n ↦ [r n]` is (modulus-free) Cauchy iff the rational diagonal is (modulus-free)
  Cauchy;
* `repDiag_converges_iff` — the two sequences have the same limits;
* `repDiag_isModulus`, `repLimit`, `repLimit_converges` — with a real modulus `ν` the diagonal has
  an explicit rational modulus and an explicit limit (tracked completeness for representative
  sequences, no choice);
* `repComplete_of_ratModSel` — with merely propositional Cauchy data the limit exists under the
  existing principle `RatModulusSelection K` (only a rational modulus is missing);
* `modulusFree_of_lifting_ratSel` — **new implication**: `SequenceLifting K` together with
  `RatModulusSelection K` gives `ModulusFreeCompleteness K`.

**The raw diagonal is refuted.**  `rawDiag_counterexample` — the diagonal `(r n).seq n` that ignores
the moduli fails: for the explicit representatives `bump n` (value `n` at index `n`, `0` elsewhere,
modulus `n+1`) all classes are `0`, but `(bump n).seq n = n` is not Cauchy.

**Choice-principle atlas.**  `choice_atlas` bundles the checked implications among `ChoiceNN`,
`SequenceLifting`, `SequenceApprox`, `CauchyApprox`, `ModulusSelection`, `RatModulusSelection`,
`UnrestrictedCompleteness` and `ModulusFreeCompleteness`.
-/

open CSR CRing
open TreeN (PathLE PathLT succ maxN)

namespace TreeR

open TField TOField

variable {K : Type} [TOField K]

/-! ## The modulus-adjusted diagonal -/

/-- **The modulus-adjusted diagonal** of a sequence of explicit representatives. -/
def repDiag (r : TreeN → CSeq K) (n : TreeN) : K := approxAt (r n) n

theorem repDiag_close (r : TreeN → CSeq K) (n : TreeN) :
    RClose (mkR (r n)) (ofQ (repDiag r n)) (eps n) :=
  approxAt_close (r n) n

theorem three_le {m n k : TreeN} (hm : PathLE (succ (succ k)) m) (hn : PathLE (succ (succ k)) n) :
    eps (K := K) m + eps (succ (succ k)) + eps n ≤ eps k :=
  TOField.le_trans (TOField.add_le_add (TOField.add_le_add_right _ (eps_le_eps hm)) (eps_le_eps hn))
    (three_eps_le k)

/-- **The diagonal is Cauchy whenever the class sequence is** (no modulus, no selection). -/
theorem repDiag_isCauchy {r : TreeN → CSeq K} (h : RCauchy (fun n => mkR (r n))) :
    IsCauchy (repDiag r) := by
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_eps_lt hδ
  obtain ⟨N0, hN0⟩ := h (succ (succ k))
  refine ⟨maxN N0 (succ (succ k)), fun m n hm hn => ?_⟩
  have hm1 := TreeN.le_of_maxN_le_left hm
  have hm2 := TreeN.le_of_maxN_le_right hm
  have hn1 := TreeN.le_of_maxN_le_left hn
  have hn2 := TreeN.le_of_maxN_le_right hn
  have h2 : RClose (mkR (r m)) (mkR (r n)) (eps (succ (succ k))) :=
    ⟨hN0 m n hm1 hn1, hN0 n m hn1 hm1⟩
  have h3 := rclose_trans (rclose_trans (rclose_symm (repDiag_close r m)) h2) (repDiag_close r n)
  exact TOField.lt_of_le_of_lt (TOField.le_trans (abs_le_of_rclose_ofQ h3) (three_le hm2 hn2)) hk

/-- **Conversely**, a Cauchy diagonal makes the class sequence Cauchy. -/
theorem rcauchy_of_repDiag {r : TreeN → CSeq K} (h : IsCauchy (repDiag r)) :
    RCauchy (fun n => mkR (r n)) := by
  intro k
  obtain ⟨N0, hN0⟩ := h (eps (succ (succ k))) (eps_pos _)
  refine ⟨maxN N0 (succ (succ k)), fun i j hi hj => ?_⟩
  have h2 : RClose (ofQ (repDiag r i)) (ofQ (repDiag r j)) (eps (succ (succ k))) :=
    rclose_ofQ (TOField.le_of_lt (hN0 i j (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hj)))
  have h3 := rclose_trans (rclose_trans (repDiag_close r i) h2) (rclose_symm (repDiag_close r j))
  exact (rclose_mono h3 (three_le (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hj))).1

/-- The class sequence and the rational diagonal are simultaneously Cauchy. -/
theorem rcauchy_iff_repDiag (r : TreeN → CSeq K) :
    RCauchy (fun n => mkR (r n)) ↔ IsCauchy (repDiag r) :=
  ⟨repDiag_isCauchy, rcauchy_of_repDiag⟩

theorem close_shift {x y z : TreeR K} {n k : TreeN} (hn : PathLE (succ k) n)
    (h1 : RClose x y (eps n)) (h2 : RClose y z (eps (succ k))) : RClose x z (eps k) := by
  have h := rclose_trans h1 h2
  refine rclose_mono h ?_
  have e := TOField.add_le_add_right (eps (K := K) (succ k)) (eps_le_eps (K := K) hn)
  rw [eps_succ_add] at e
  exact e

/-- **Same limits**: the class sequence converges to `L` iff the rational diagonal does. -/
theorem repDiag_converges_iff (r : TreeN → CSeq K) (L : TreeR K) :
    ConvergesTo (fun n => mkR (r n)) L ↔ ConvergesTo (fun n => ofQ (repDiag r n)) L := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h (succ k)
    refine ⟨maxN N (succ k), fun n hn => ?_⟩
    exact close_shift (TreeN.le_of_maxN_le_right hn) (rclose_symm (repDiag_close r n))
      (hN n (TreeN.le_of_maxN_le_left hn))
  · intro h k
    obtain ⟨N, hN⟩ := h (succ k)
    refine ⟨maxN N (succ k), fun n hn => ?_⟩
    exact close_shift (TreeN.le_of_maxN_le_right hn) (repDiag_close r n)
      (hN n (TreeN.le_of_maxN_le_left hn))

/-- The rational modulus of the diagonal of a real Cauchy sequence with modulus `ν`. -/
def repMod (ν : TreeN → TreeN) (k : TreeN) : TreeN := maxN (ν (succ (succ k))) (succ (succ k))

/-- **Tracked case**: with a real modulus, the diagonal has the explicit rational modulus
`repMod ν`. -/
theorem repDiag_isModulus {r : TreeN → CSeq K} {ν : TreeN → TreeN}
    (h : RCauchyMod (fun n => mkR (r n)) ν) : IsModulus (repDiag r) (repMod ν) := by
  intro k m n hm hn
  have h2 : RClose (mkR (r m)) (mkR (r n)) (eps (succ (succ k))) :=
    ⟨h _ m n (TreeN.le_of_maxN_le_left hm) (TreeN.le_of_maxN_le_left hn),
      h _ n m (TreeN.le_of_maxN_le_left hn) (TreeN.le_of_maxN_le_left hm)⟩
  have h3 := rclose_trans (rclose_trans (rclose_symm (repDiag_close r m)) h2) (repDiag_close r n)
  exact TOField.le_trans (abs_le_of_rclose_ofQ h3)
    (three_le (TreeN.le_of_maxN_le_right hm) (TreeN.le_of_maxN_le_right hn))

/-- The explicit Cauchy data of the diagonal. -/
def repSeq (r : TreeN → CSeq K) (ν : TreeN → TreeN) (h : RCauchyMod (fun n => mkR (r n)) ν) :
    CSeq K :=
  ⟨repDiag r, repMod ν, repDiag_isModulus h⟩

/-- **The explicit limit** of a modulated Cauchy sequence of explicit representatives. -/
def repLimit (r : TreeN → CSeq K) (ν : TreeN → TreeN) (h : RCauchyMod (fun n => mkR (r n)) ν) :
    TreeR K :=
  mkR (repSeq r ν h)

/-- **Tracked completeness for representative sequences** (no choice principle). -/
theorem repLimit_converges (r : TreeN → CSeq K) (ν : TreeN → TreeN)
    (h : RCauchyMod (fun n => mkR (r n)) ν) :
    ConvergesTo (fun n => mkR (r n)) (repLimit r ν h) :=
  (repDiag_converges_iff r _).mpr (ofQ_seq_converges (repSeq r ν h))

/-- **Modulus-free case**: with only propositional Cauchy data, a limit exists under rational
modulus selection (applied to the diagonal, never to quotient representatives). -/
theorem repComplete_of_ratModSel (hsel : RatModulusSelection K) (r : TreeN → CSeq K)
    (h : RCauchy (fun n => mkR (r n))) : ∃ L, ConvergesTo (fun n => mkR (r n)) L := by
  obtain ⟨μ, hμ⟩ := hsel _ (repDiag_isCauchy h)
  exact ⟨mkR ⟨repDiag r, μ, hμ⟩, (repDiag_converges_iff r _).mpr (ofQ_seq_converges ⟨repDiag r, μ, hμ⟩)⟩

/-- **New implication**: representative lifting plus rational modulus selection give modulus-free
completeness. -/
theorem modulusFree_of_lifting_ratSel (hl : SequenceLifting K) (hsel : RatModulusSelection K) :
    ModulusFreeCompleteness K := by
  intro f hf
  obtain ⟨g, hg⟩ := hl f
  have e : (fun n => mkR (g n)) = f := funext hg
  have hf' : RCauchy (fun n => mkR (g n)) := by rw [e]; exact hf
  obtain ⟨L, hL⟩ := repComplete_of_ratModSel hsel g hf'
  rw [e] at hL
  exact ⟨L, hL⟩

/-! ## The raw diagonal ignoring the moduli: a counterexample -/

/-- Value `natCast n` at index `n`, `0` elsewhere. -/
def bumpVal (n m : TreeN) : K :=
  match TreeN.decEq m n with
  | isTrue _ => natCast n
  | isFalse _ => 𝟘

theorem bumpVal_self (n : TreeN) : bumpVal (K := K) n n = natCast n := by
  unfold bumpVal
  cases TreeN.decEq n n with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem bumpVal_ne {n m : TreeN} (h : m ≠ n) : bumpVal (K := K) n m = 𝟘 := by
  unfold bumpVal
  cases TreeN.decEq m n with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem ne_of_succ_le {n m : TreeN} (h : PathLE (succ n) m) : m ≠ n := fun e => by
  rw [e] at h
  exact TreeN.lt_irrefl n (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) h)

/-- The explicit representative `bump n` (modulus `n + 1`). -/
def bump (n : TreeN) : CSeq K where
  seq := bumpVal n
  mod := fun _ => succ n
  isMod := fun k m m' hm hm' => by
    rw [bumpVal_ne (ne_of_succ_le hm), bumpVal_ne (ne_of_succ_le hm'), add_neg_cancel, abs_zero]
    exact eps_nonneg k

/-- Every `bump n` represents `0`. -/
theorem mkR_bump (n : TreeN) : mkR (bump (K := K) n) = ofQ 𝟘 := by
  apply mkR_sound
  intro k
  refine ⟨succ n, fun m hm => ?_⟩
  show abs (bumpVal n m + -(𝟘 : K)) ≤ eps k
  rw [bumpVal_ne (ne_of_succ_le hm), add_neg_cancel, abs_zero]
  exact eps_nonneg k

/-- **The raw diagonal fails (§6).**  The class sequence `n ↦ [bump n]` is constant (hence Cauchy,
with any modulus), while the raw diagonal `(bump n).seq n = n` is not Cauchy; the
modulus-adjusted diagonal `repDiag bump` is identically `0`. -/
theorem rawDiag_counterexample :
    (∀ n, mkR (bump (K := K) n) = ofQ 𝟘) ∧ RCauchyMod (fun n => mkR (bump (K := K) n)) (fun k => k) ∧
      ¬ IsCauchy (fun n => (bump (K := K) n).seq n) ∧ (∀ n, repDiag (bump (K := K)) n = 𝟘) := by
  refine ⟨mkR_bump, fun k i j _ _ => ?_, fun h => ?_, fun n => ?_⟩
  · show mkR (bump (K := K) i) ≤ mkR (bump (K := K) j) + ofQ (eps k)
    rw [mkR_bump, mkR_bump]
    exact (rclose_self _ (eps k) (eps_nonneg k)).1
  · obtain ⟨N, hN⟩ := h 𝟙 (TOField.zero_lt_one : (𝟘 : K) < 𝟙)
    have h1 : abs ((bump (K := K) (succ N)).seq (succ N) + -(bump (K := K) N).seq N) < 𝟙 :=
      hN (succ N) N (TreeN.le_of_lt (TreeN.lt_succ_self N)) (TreeN.le_refl N)
    have e1 : (bump (K := K) (succ N)).seq (succ N) = 𝟙 + natCast N := bumpVal_self (succ N)
    have e2 : (bump (K := K) N).seq N = natCast N := bumpVal_self N
    rw [e1, e2, add_assoc, add_neg_cancel, add_zero, TOField.abs_of_pos TOField.zero_lt_one] at h1
    exact TOField.lt_irrefl _ h1
  · show bumpVal n (succ n) = 𝟘
    exact bumpVal_ne (ne_of_succ_le (TreeN.le_refl _))

/-! ## The choice-principle atlas -/

/-- **Checked implications** between the existing completeness and selection principles (all
statements are existing Foundation theorems except the last, `modulusFree_of_lifting_ratSel`). -/
theorem choice_atlas :
    (ChoiceNN → SequenceApprox K) ∧ (ChoiceNN → RatModulusSelection K) ∧
    (ChoiceNN → ModulusSelection K) ∧ (SequenceLifting K → SequenceApprox K) ∧
    (SequenceApprox K → CauchyApprox K) ∧ (CauchyApprox K → UnrestrictedCompleteness K) ∧
    (UnrestrictedCompleteness K → CauchyApprox K) ∧
    (ModulusFreeCompleteness K → UnrestrictedCompleteness K) ∧
    (ModulusSelection K → RatModulusSelection K) ∧
    (ModulusSelection K → UnrestrictedCompleteness K → ModulusFreeCompleteness K) ∧
    (ChoiceNN → ModulusFreeCompleteness K) ∧
    (SequenceLifting K → RatModulusSelection K → ModulusFreeCompleteness K) :=
  ⟨seqApprox_of_choice, ratModulusSelection_of_choice, modulusSelection_of_choice,
    seqApprox_of_lifting, cauchyApprox_of_seqApprox, complete_of_cauchyApprox,
    cauchyApprox_of_complete, complete_of_modulusFree, ratModulusSelection_of_modulusSelection,
    modulusFree_of_modulusSelection, modulusFreeComplete_of_choice, modulusFree_of_lifting_ratSel⟩

end TreeR

end
