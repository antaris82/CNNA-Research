module

public import LocalStar.BarycentricMetric
public import LocalStar.ScalarSearch

@[expose] public section

/-!
# Task 32D — coding of rational barycentric points by `TreeN`, and reduction of `BaryChoice`
to the Foundation principle `ChoiceNN`

* **Generic coding-choice reduction** (Phase A): `ChoiceInto A` is countable choice for
  `TreeN`-indexed families of `A`-valued witnesses (so `TreeR.ChoiceNN` is literally
  `ChoiceInto TreeN`, `choiceNN_iff`).  `choiceInto_of_decoder`: a total decoder
  `decode : TreeN → A` with propositional surjectivity `∀ a, ∃ n, decode n = a` reduces
  `ChoiceInto A` to `ChoiceNN` (the predicate is pulled back along `decode`; no decidability of
  the predicate, no choice principle).  `choiceInto_of_surj` is the same transfer between
  arbitrary types.
* **Constructive countability of `BaryPtE b`** (Phase B), built only from the existing pairing
  decoder `Scalar.pairDec`, the Foundation word/list carriers and the Foundation rational carrier:
  - `decListO` / `decList` — a fuel-bounded, structurally recursive decoder of finite lists from an
    `Option`-valued element decoder; `decList_surj`;
  - `decChild` (child addresses, `none` off the alphabet; arity zero has no child), `decWord`
    (finite words) with the explicit search-based encoder `encWord` (`decWord_encWord`), `decZ` (integers via `TreeZ.mkZ`), `decFrac`, `decQ` (classes `TreeQ.ofF` of
    fraction data in the common `QStar`), each with a surjectivity theorem;
  - `decPair`, `decCoefList` — finite lists of (vertex, coefficient) pairs;
  - `lookupQ`, `codeFinPot` — the finitely supported coefficient function of such a list (first
    occurrence wins; support witness = the listed vertices);
  - `validB` — the Boolean barycentric test (all listed coefficients nonnegative and total `1`,
    decided with the order decision procedure of `QStar`); `ptOfCode` returns the coded point when
    the test succeeds and the root vertex point otherwise;
  - `baryDecode b : TreeN → BaryPtE b` — a total decoder, and **`baryDecode_surj`**.
* **`BaryChoice`** (relocated here unchanged from `LocalStar.BarycentricFlowCauchy`, same fully
  qualified name, type and value) and **`baryChoice_of_choiceNN : TreeR.ChoiceNN → BaryChoice b`**.

Representatives of quotient classes are used only inside proofs of propositions (`Quot.ind`,
`TreeQ.ind_ofF`); no representative is selected as data.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ)

namespace LocalStar

namespace SComplex

open FTree Ground Energy

/-! ## Phase A. The generic coding-choice reduction -/

/-- **Countable choice into `A`**: `TreeN`-indexed families of `A`-valued witnesses admit a
selection function. -/
def ChoiceInto (A : Type) : Prop :=
  ∀ P : TreeN → A → Prop, (∀ k, ∃ a, P k a) → ∃ f : TreeN → A, ∀ k, P k (f k)

/-- The Foundation principle `ChoiceNN` is exactly countable choice into `TreeN`. -/
theorem choiceNN_iff : TreeR.ChoiceNN ↔ ChoiceInto TreeN := Iff.rfl

/-- **Transfer of countable choice along a surjection** `g : A → B` (propositional
surjectivity suffices). -/
theorem choiceInto_of_surj {A B : Type} (hA : ChoiceInto A) (g : A → B)
    (hg : ∀ y : B, ∃ x, g x = y) : ChoiceInto B := by
  intro P hP
  obtain ⟨f, hf⟩ := hA (fun k x => P k (g x)) (fun k => by
    obtain ⟨y, hy⟩ := hP k
    obtain ⟨x, hx⟩ := hg y
    exact ⟨x, show P k (g x) by rw [hx]; exact hy⟩)
  exact ⟨fun k => g (f k), hf⟩

/-- **Phase A. Generic coding-choice reduction**: a total decoder `decode : TreeN → A` that is
(propositionally) surjective reduces countable choice into `A` to `TreeR.ChoiceNN`.  The predicate
`P k a` is pulled back to `Q k n := P k (decode n)`; no decidability of `P` is required. -/
theorem choiceInto_of_decoder {A : Type} (hN : TreeR.ChoiceNN) (decode : TreeN → A)
    (hs : ∀ a : A, ∃ n, decode n = a) : ChoiceInto A :=
  choiceInto_of_surj ((choiceNN_iff).mp hN) decode hs

/-- Phase A, unfolded form. -/
theorem choice_of_decoder {A : Type} (hN : TreeR.ChoiceNN) (decode : TreeN → A)
    (hs : ∀ a : A, ∃ n, decode n = a) (P : TreeN → A → Prop) (hP : ∀ k, ∃ a, P k a) :
    ∃ f : TreeN → A, ∀ k, P k (f k) :=
  choiceInto_of_decoder hN decode hs P hP

/-! ## Phase B.1. Finite lists from an element decoder -/

/-- Prepend an optional element. -/
def optCons {A : Type} : Option A → List A → List A
  | some a, l => a :: l
  | none, l => l

/-- **Fuel-bounded list decoder**: code `0` is the empty list; code `m + 1` decodes
`pairDec m = (i, j)` as the optional head `d i` followed by the list with code `j` (`j ≤ m`). -/
def decListO {A : Type} (d : TreeN → Option A) : TreeN → TreeN → List A
  | [], _ => []
  | _ :: _, [] => []
  | _ :: fuel, _ :: m => optCons (d (Scalar.pairDec m).1) (decListO d fuel (Scalar.pairDec m).2)

/-- **The list decoder** (fuel = the code itself). -/
def decList {A : Type} (d : TreeN → Option A) (n : TreeN) : List A := decListO d n n

theorem decListO_stable {A : Type} {d : TreeN → Option A} (hd : ∀ a, ∃ i, d i = some a) :
    (l : List A) → ∃ n, ∀ fuel, PathLE n fuel → decListO d fuel n = l
  | [] => ⟨[], fun fuel _ => by cases fuel <;> rfl⟩
  | a :: l => by
    obtain ⟨n, hn⟩ := decListO_stable hd l
    obtain ⟨i, hi⟩ := hd a
    obtain ⟨m, hm⟩ := Scalar.pairDec_surj i n
    have hnm : PathLE n m := by
      have h := Scalar.pairDec_snd_le m
      rw [hm] at h
      exact h
    refine ⟨succ m, fun fuel hf => ?_⟩
    cases hf with
    | succ_le c e h =>
      show optCons (d (Scalar.pairDec m).1) (decListO d _ (Scalar.pairDec m).2) = a :: l
      rw [hm]
      show optCons (d i) (decListO d _ n) = a :: l
      rw [hi, hn _ (TreeN.le_trans hnm h)]
      rfl

/-- **Surjectivity of the list decoder** from surjectivity of the element decoder. -/
theorem decList_surj {A : Type} {d : TreeN → Option A} (hd : ∀ a, ∃ i, d i = some a)
    (l : List A) : ∃ n, decList d n = l := by
  obtain ⟨n, hn⟩ := decListO_stable hd l
  exact ⟨n, hn n (TreeN.le_refl n)⟩

/-! ## Phase B.2. Child addresses and finite words -/

/-- **Child addresses**: the code `i` is the child `i` when `i < b`, and nothing otherwise. -/
def decChild (b : TreeN) (i : TreeN) : Option (Child b) :=
  if h : PathLT i b then some ⟨i, h⟩ else none

theorem decChild_idx {b : TreeN} (c : Child b) : decChild b c.idx = some c := by
  unfold decChild
  rw [dite_eq_left c.lt]

theorem decChild_surj {b : TreeN} (c : Child b) : ∃ i, decChild b i = some c :=
  ⟨c.idx, decChild_idx c⟩

/-- **Finite words** `Word (Child b)` from `TreeN` codes. -/
def decWord (b : TreeN) (n : TreeN) : Word (Child b) := decList (decChild b) n

theorem decWord_surj {b : TreeN} (w : Word (Child b)) : ∃ n, decWord b n = w :=
  decList_surj decChild_surj w

/-- **An explicit word encoder**: the first code decoding to `w`, found by the terminating search
`Scalar.searchFirst` (the test is decidable equality of words; termination comes from
`decWord_surj`).  No choice principle is involved. -/
def encWord {b : TreeN} (w : Word (Child b)) : TreeN :=
  Scalar.searchFirst (fun n => decide (decWord b n = w))
    (match decWord_surj w with | ⟨n, hn⟩ => ⟨n, decide_eq_true hn⟩)

theorem decWord_encWord {b : TreeN} (w : Word (Child b)) : decWord b (encWord w) = w :=
  of_decide_eq_true (Scalar.searchFirst_spec (fun n => decide (decWord b n = w)) _)

/-! ## Phase B.3. Intrinsic integers and rationals -/

/-- Integers: `n ↦ mkZ (pairDec n)` (normalized signed difference). -/
def decZ (n : TreeN) : TreeZ := TreeZ.mkZ (Scalar.pairDec n).1 (Scalar.pairDec n).2

theorem decZ_surj (z : TreeZ) : ∃ n, decZ n = z := by
  obtain ⟨n, hn⟩ := Scalar.pairDec_surj z.pos z.neg
  refine ⟨n, ?_⟩
  unfold decZ
  rw [hn]
  exact TreeZ.mkZ_self z

/-- Fraction data: numerator code and denominator `j + 1`. -/
def decFrac (n : TreeN) : Frac :=
  ⟨decZ (Scalar.pairDec n).1, succ (Scalar.pairDec n).2, TreeN.zero_lt_succ _⟩

theorem decFrac_surj (f : Frac) : ∃ n, decFrac n = f := by
  obtain ⟨num, den, pos⟩ := f
  cases pos with
  | zero_lt c j =>
    obtain ⟨i, hi⟩ := decZ_surj num
    obtain ⟨n, hn⟩ := Scalar.pairDec_surj i j
    refine ⟨n, ?_⟩
    unfold decFrac
    apply Frac.ext
    · show decZ (Scalar.pairDec n).1 = num
      rw [hn]
      exact hi
    · show succ (Scalar.pairDec n).2 = c :: j
      rw [hn]
      cases c
      rfl

/-- **Rationals**: the class in the common `QStar` of the decoded fraction datum. -/
def decQ (n : TreeN) : QStar := TreeQ.ofF (α := ChildOmega) (decFrac n)

theorem decQ_surj (x : QStar) : ∃ n, decQ n = x := by
  induction x using TreeQ.ind_ofF with
  | h f =>
    obtain ⟨n, hn⟩ := decFrac_surj f
    exact ⟨n, by unfold decQ; rw [hn]⟩

/-! ## Phase B.4. Finite lists of vertex–coefficient pairs -/

variable {b : TreeN}

/-- A (vertex, coefficient) pair. -/
def decPair (b : TreeN) (n : TreeN) : Option (Word (Child b) × QStar) :=
  some (decWord b (Scalar.pairDec n).1, decQ (Scalar.pairDec n).2)

theorem decPair_surj (p : Word (Child b) × QStar) : ∃ n, decPair b n = some p := by
  obtain ⟨w, x⟩ := p
  obtain ⟨i, hi⟩ := decWord_surj w
  obtain ⟨j, hj⟩ := decQ_surj x
  obtain ⟨n, hn⟩ := Scalar.pairDec_surj i j
  refine ⟨n, ?_⟩
  unfold decPair
  rw [hn, hi, hj]

/-- Finite lists of (vertex, coefficient) pairs. -/
def decCoefList (b : TreeN) (n : TreeN) : List (Word (Child b) × QStar) := decList (decPair b) n

theorem decCoefList_surj (l : List (Word (Child b) × QStar)) : ∃ n, decCoefList b n = l :=
  decList_surj decPair_surj l

/-- The coefficient of `v` in a pair list (first occurrence; `0` if unlisted). -/
def lookupQ : List (Word (Child b) × QStar) → Word (Child b) → QStar
  | [], _ => 𝟘
  | p :: l, v => if v = p.1 then p.2 else lookupQ l v

theorem lookupQ_vanish : (l : List (Word (Child b) × QStar)) → (v : Word (Child b)) →
    ¬ InL v (mapL Prod.fst l) → lookupQ l v = 𝟘
  | [], _, _ => rfl
  | p :: l, v, h => by
    show (if v = p.1 then p.2 else lookupQ l v) = 𝟘
    rw [ite_eq_right (fun e => h (Or.inl e))]
    exact lookupQ_vanish l v (fun h' => h (Or.inr h'))

/-- The finitely supported coefficient function of a pair list. -/
def codeFinPot (l : List (Word (Child b) × QStar)) : FinPot b :=
  ⟨lookupQ l, mapL Prod.fst l, lookupQ_vanish l⟩

theorem lookupQ_map_mem (f : Word (Child b) → QStar) {v : Word (Child b)} :
    (S : List (Word (Child b))) → InL v S → lookupQ (mapL (fun u => (u, f u)) S) v = f v
  | [], h => h.elim
  | u :: S, h => by
    show (if v = u then f u else lookupQ (mapL (fun u => (u, f u)) S) v) = f v
    match decEq v u with
    | isTrue e => rw [ite_eq_left e, e]
    | isFalse ne =>
      rw [ite_eq_right ne]
      exact lookupQ_map_mem f S (h.resolve_left ne)

theorem lookupQ_map_not_mem (f : Word (Child b) → QStar) {v : Word (Child b)} :
    (S : List (Word (Child b))) → ¬ InL v S → lookupQ (mapL (fun u => (u, f u)) S) v = 𝟘
  | [], _ => rfl
  | u :: S, h => by
    show (if v = u then f u else lookupQ (mapL (fun u => (u, f u)) S) v) = 𝟘
    rw [ite_eq_right (fun e => h (Or.inl e))]
    exact lookupQ_map_not_mem f S (fun h' => h (Or.inr h'))

/-! ## Phase B.5. Barycentric normalization test and the decoder -/

/-- All listed coefficients are nonnegative (decided). -/
def nonnegB : List (Word (Child b) × QStar) → Bool
  | [] => true
  | p :: l => decide (𝟘 ≤ p.2) && nonnegB l

theorem lookupQ_nonneg : (l : List (Word (Child b) × QStar)) → nonnegB l = true →
    (v : Word (Child b)) → 𝟘 ≤ lookupQ l v
  | [], _, _ => TOField.le_refl _
  | p :: l, h, v => by
    have h1 : decide (𝟘 ≤ p.2) = true ∧ nonnegB l = true := Bool.and_eq_true_iff.mp h
    show 𝟘 ≤ (if v = p.1 then p.2 else lookupQ l v)
    match decEq v p.1 with
    | isTrue e => rw [ite_eq_left e]; exact of_decide_eq_true h1.1
    | isFalse ne => rw [ite_eq_right ne]; exact lookupQ_nonneg l h1.2 v

/-- The rational number is `1` (decided by the two order tests). -/
def eqOneB (x : QStar) : Bool := decide (x ≤ 𝟙) && decide (𝟙 ≤ x)

theorem eq_one_of_eqOneB {x : QStar} (h : eqOneB x = true) : x = 𝟙 := by
  have h1 := Bool.and_eq_true_iff.mp h
  exact TOField.le_antisymm (of_decide_eq_true h1.1) (of_decide_eq_true h1.2)

theorem eqOneB_one : eqOneB (𝟙 : QStar) = true := by
  unfold eqOneB
  rw [decide_eq_true (TOField.le_refl (𝟙 : QStar))]
  rfl

/-- **The barycentric test** of a pair list: nonnegative coefficients of total `1`. -/
def validB (l : List (Word (Child b) × QStar)) : Bool := nonnegB l && eqOneB (total (codeFinPot l))

/-- **The point coded by a pair list** (the root vertex point for an invalid list). -/
def ptOfCode (l : List (Word (Child b) × QStar)) : BaryPt b :=
  if h : validB l = true then
    { coef := codeFinPot l
      nonneg := lookupQ_nonneg l (Bool.and_eq_true_iff.mp h).1
      total_one := eq_one_of_eqOneB (Bool.and_eq_true_iff.mp h).2 }
  else vertexPt []

theorem ptOfCode_coef_of_valid {l : List (Word (Child b) × QStar)} (h : validB l = true) :
    (ptOfCode l).coef = codeFinPot l := by
  unfold ptOfCode
  rw [dite_eq_left h]

theorem ptOfCode_of_invalid {l : List (Word (Child b) × QStar)} (h : ¬ validB l = true) :
    ptOfCode l = vertexPt [] := by
  unfold ptOfCode
  rw [dite_eq_right h]

/-- **The total barycentric decoder** `TreeN → BaryPtE b`. -/
def baryDecode (b : TreeN) (n : TreeN) : BaryPtE b := BaryPtE.mk (ptOfCode (decCoefList b n))

/-- The canonical pair list of a barycentric structure (over its duplicate-free support). -/
def codeList (p : BaryPt b) : List (Word (Child b) × QStar) :=
  mapL (fun u => (u, p.coef.fn u)) (dedupL p.coef.supp)

theorem lookupQ_codeList (p : BaryPt b) (v : Word (Child b)) :
    lookupQ (codeList p) v = p.coef.fn v := by
  cases e : memB v (dedupL p.coef.supp) with
  | true => exact lookupQ_map_mem p.coef.fn _ ((memB_iff v _).mp e)
  | false =>
    have h := (memB_false_iff v _).mp e
    unfold codeList
    rw [lookupQ_map_not_mem p.coef.fn _ h]
    exact (p.coef.vanish v (fun h' => h ((mem_dedupL _ v).mpr h'))).symm

theorem nonnegB_map (f : Word (Child b) → QStar) (hf : ∀ v, 𝟘 ≤ f v) :
    (S : List (Word (Child b))) → nonnegB (mapL (fun u => (u, f u)) S) = true
  | [] => rfl
  | u :: S => by
    show (decide (𝟘 ≤ f u) && nonnegB (mapL (fun u => (u, f u)) S)) = true
    rw [decide_eq_true (hf u), nonnegB_map f hf S]
    rfl

theorem validB_codeList (p : BaryPt b) : validB (codeList p) = true := by
  have he : FinPot.Eqv (codeFinPot (codeList p)) p.coef := lookupQ_codeList p
  unfold validB
  rw [total_eqv he, p.total_one, eqOneB_one, codeList, nonnegB_map p.coef.fn p.nonneg]
  rfl

/-- The canonical code list decodes to the original point, up to extensional equality. -/
theorem ptOfCode_codeList (p : BaryPt b) : BaryPt.Eqv (ptOfCode (codeList p)) p := fun v => by
  show (ptOfCode (codeList p)).coef.fn v = p.coef.fn v
  rw [ptOfCode_coef_of_valid (validB_codeList p)]
  exact lookupQ_codeList p v

/-- **Phase B. Constructive countability of the extensional rational barycentric points**: the
total decoder `baryDecode b` is surjective (proposition-level; quotient representatives are used
only inside this proof). -/
theorem baryDecode_surj (x : BaryPtE b) : ∃ n, baryDecode b n = x := by
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨n, hn⟩ := decCoefList_surj (codeList p)
    refine ⟨n, ?_⟩
    unfold baryDecode
    rw [hn]
    exact Quot.sound (ptOfCode_codeList p)

/-! ## Phase C (choice part). `ChoiceNN → BaryChoice` -/

/-- **Countable choice for sequences of rational barycentric points** (an explicit hypothesis; it is
not proved and not assumed anywhere else).  Relocated unchanged from
`LocalStar.BarycentricFlowCauchy` (Task 32C). -/
def BaryChoice (b : TreeN) : Prop :=
  ∀ P : TreeN → BaryPtE b → Prop, (∀ k, ∃ x, P k x) → ∃ f : TreeN → BaryPtE b, ∀ k, P k (f k)

theorem baryChoice_iff (b : TreeN) : BaryChoice b ↔ ChoiceInto (BaryPtE b) := Iff.rfl

/-- **S2. `ChoiceNN` implies `BaryChoice b`** (for every arity `b`), through the surjective
decoder `baryDecode b`. -/
theorem baryChoice_of_choiceNN (hN : TreeR.ChoiceNN) : BaryChoice b :=
  choiceInto_of_decoder hN (baryDecode b) baryDecode_surj

end SComplex

end LocalStar

end
