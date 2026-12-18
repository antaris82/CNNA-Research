import Phase3_0212.C105Scan
import TreeAnalysis.CompletenessStrength
import PrimitiveTree.FiniteWords
-- CL-105 (claim e857e0ff1e844777a4b49880232c1709): accepted candidate file candidates/CL-105/e857e0ff1e844777a4b49880232c1709/C105Budget.lean, body verbatim; integrated as native module Phase3_0212.C105Budget; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps

namespace LocalStar.Rootless

open SComplex

local notation "R" => TreeR QStar

def c105Count {ι : Type} (L : List ι) : QStar :=
    natCast (Word.depth L)

def c105Den {ι : Type} (L : List ι) : QStar :=
    c105Count L + c105Count L + c105Count L + 𝟙

theorem c105_count_nonneg {ι : Type} (L : List ι) : 𝟘 ≤ c105Count L :=
    TOField.natCast_le (TreeN.zero_le _)

theorem c105_den_pos {ι : Type} (L : List ι) : 𝟘 < c105Den L := by
    have hc := c105_count_nonneg L
    have h := add_le_add (add_le_add hc hc) hc
    rw [add_zero,add_zero] at h
    have hh := add_le_add h (le_refl (𝟙 : QStar))
    rw [zero_add] at hh
    exact lt_of_lt_of_le zero_lt_one hh

def c105Precision {ι : Type} (L : List ι) (b : QStar) : TreeN :=
    epsIndex (inv (c105Den L) * b)

def c105Error {ι : Type} (L : List ι) (b : QStar) : QStar :=
    eps (c105Precision L b)


theorem c105_q_mul_lt_left {a x y : QStar} (ha : 𝟘 < a) (h : x < y) : a*x < a*y :=
    TOField.lt_of_le_of_ne (mul_le_mul_of_nonneg_left (le_of_lt ha) (le_of_lt h))
      (fun he => TOField.ne_of_lt h (TField.mul_left_cancel' (LocalStar.ne_zero_of_pos ha) he))

theorem c105_error_safe {ι : Type} (L : List ι) {b : QStar} (hb : 𝟘 < b) :
    c105Count L * (c105Error L b + c105Error L b + c105Error L b) < b := by
    have hd := c105_den_pos L
    have he : c105Error L b < inv (c105Den L) * b :=
        eps_epsIndex_lt (mul_pos (inv_pos hd) hb)
    have hmul := c105_q_mul_lt_left hd he
    rw [← mul_assoc, mul_inv_cancel' (LocalStar.ne_zero_of_pos hd), one_mul] at hmul
    let N := c105Count L
    let e := c105Error L b
    have hdle : N + N + N ≤ c105Den L := by
        unfold c105Den
        have h := add_le_add (le_refl (N+N+N)) (le_of_lt (zero_lt_one (K := QStar)))
        rwa [add_zero] at h
    have hh := mul_le_mul_of_nonneg_right (eps_nonneg (c105Precision L b)) hdle
    rw [right_distrib, right_distrib, ← left_distrib, ← left_distrib] at hh
    exact lt_of_le_of_lt hh hmul

theorem c105_real_constant_sum {ι : Type} (L : List ι) (z : QStar) :
    sumRL L (fun _ => ofQ z) = ofQ (c105Count L * z) := by
    induction L with
    | nil =>
        change (𝟘 : R) = ofQ ((𝟘 : QStar) * z)
        rw [zero_mul,ofQ_zero]
    | cons i l ih =>
        rw [sumRL_cons,ih,← ofQ_add]
        apply congrArg ofQ
        change z + (natCast (Word.depth l) : QStar) * z =
            (natCast (UnitChild.only :: Word.depth l) : QStar) * z
        rw [natCast_cons,right_distrib,one_mul]

def c105Approx {ι : Type} (L : List ι) (b : QStar) (w : ι → CSeq QStar) (i : ι) : QStar :=
    approxAt (w i) (c105Precision L b)

def c105BudgetScan {ι : Type} (L : List ι) (b : QStar) (w : ι → CSeq QStar) : Option ι :=
    ffEWFirstAbove (c105Approx L b w) (c105Error L b + c105Error L b) L

theorem c105_scan_some_margin {ι : Type} (L : List ι) (b : QStar) (w : ι → CSeq QStar)
    {j : ι} (h : c105BudgetScan L b w = some j) :
    InL j L ∧ ofQ (c105Error L b) < mkR (w j) := by
    let e := c105Error L b
    have hs := ff_ew_first_above_some (c105Approx L b w) (e+e) L j h
    have hcl := (approxAt_close (w j) (c105Precision L b)).2
    change ofQ (c105Approx L b w j) ≤ mkR (w j) + ofQ e at hcl
    have hh := TreeR.lt_of_lt_of_le (ofQ_lt_ofQ hs.2) hcl
    rw [ofQ_add] at hh
    have h' := TreeR.add_lt_add_right (-ofQ e) hh
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at h'
    exact ⟨hs.1,h'⟩

theorem c105_scan_ne_none {ι : Type} (L : List ι) {b : QStar} (hb : 𝟘 < b) (w : ι → CSeq QStar)
    (htotal : ofQ b ≤ sumRL L (fun i => mkR (w i))) :
    c105BudgetScan L b w ≠ none := by
    intro hn
    let e := c105Error L b
    have hs := ff_ew_first_above_none (c105Approx L b w) (e+e) L hn
    have hbound (j : ι) (hj : InL j L) : mkR (w j) ≤ ofQ (e+e+e) := by
        have hq : c105Approx L b w j ≤ e+e := TOField.le_of_not_lt (hs j hj)
        have hcl := (approxAt_close (w j) (c105Precision L b)).1
        rw [ofQ_add]
        exact TreeR.le_trans hcl (TreeR.add_le_add_right (ofQ e) (ofQ_le_ofQ hq))
    have hall := sumRL_le L hbound
    rw [c105_real_constant_sum] at hall
    exact (TreeR.not_lt_of_le (TreeR.le_trans htotal hall)) (ofQ_lt_ofQ (c105_error_safe L hb))

def c105PositiveLabel {ι : Type} (L : List ι) (b : QStar) (hb : 𝟘 < b) (w : ι → CSeq QStar)
    (htotal : ofQ b ≤ sumRL L (fun i => mkR (w i))) :
    {j : ι // InL j L ∧ ofQ (c105Error L b) < mkR (w j)} :=
    match hs : c105BudgetScan L b w with
    | none => (c105_scan_ne_none L hb w htotal hs).elim
    | some j => ⟨j,c105_scan_some_margin L b w hs⟩

def c105SingletonLabel {ι : Type} [DecidableEq ι] (L : List ι) (hL : NodupL L)
    (b : QStar) (hb : 𝟘 < b) (w : ι → CSeq QStar)
    (htotal : ofQ b ≤ sumRL L (fun i => mkR (w i)))
    (hpair : ∀ i j, InL i L → InL j L → i ≠ j → mkR (w i)*mkR (w j) = 𝟘) :
    {j : ι // InL j L ∧ ofQ (c105Error L b) < mkR (w j) ∧
        mkR (w j) = sumRL L (fun i => mkR (w i)) ∧
        ∀ i, InL i L → i ≠ j → mkR (w i) = 𝟘} := by
    let j := c105PositiveLabel L b hb w htotal
    have hε : 𝟘 < ofQ (c105Error L b) := by
        rw [← ofQ_zero (K := QStar)]
        exact ofQ_lt_ofQ (eps_pos _)
    have hpos := TreeR.lt_trans hε j.property.2
    have hz (i : ι) (hi : InL i L) (hne : i ≠ j.val) : mkR (w i) = 𝟘 :=
        TreeR.eq_zero_of_mul_eq_zero_of_apart (Or.inr hpos) (hpair j.val i j.property.1 hi (Ne.symm hne))
    have hsingle : NodupL [j.val] := ⟨fun h => h.elim,True.intro⟩
    have hsub : ∀ i, InL i [j.val] → InL i L := by
        intro i hi
        change i = j.val ∨ False at hi
        cases hi with
        | inl he => rw [he]; exact j.property.1
        | inr hf => exact hf.elim
    have he := sumRL_sub_carrier (f := fun i => mkR (w i)) hsingle hL hsub
        (fun i hi hn => hz i hi (fun e => hn (Or.inl e)))
    rw [sumRL_single] at he
    exact ⟨j.val,j.property.1,j.property.2,he,hz⟩

theorem c105_unique_positive {ι : Type} {L : List ι} {f : ι → R} {i j : ι} [DecidableEq ι]
    (hi : InL i L) (hp : 𝟘 < f i)
    (hz : ∀ k, InL k L → k ≠ j → f k = 𝟘) : i = j := by
    by_cases h : i = j
    · exact h
    · rw [hz i hi h] at hp
      exact False.elim (TreeR.lt_irrefl _ hp)

theorem c105_normalized_label {ι : Type} [DecidableEq ι] (L : List ι) (hL : NodupL L)
    (w : ι → CSeq QStar)
    (htotal : sumRL L (fun i => mkR (w i)) = 𝟙)
    (hpair : ∀ i j, InL i L → InL j L → i ≠ j → mkR (w i)*mkR (w j) = 𝟘) :
    ∃ j, (InL j L ∧ mkR (w j) = 𝟙) ∧
        ∀ i, (InL i L ∧ mkR (w i) = 𝟙) → i = j := by
    have ht : ofQ (𝟙 : QStar) ≤ sumRL L (fun i => mkR (w i)) := by
        rw [ofQ_one,htotal]
        exact TreeR.le_refl _
    let j := c105SingletonLabel L hL 𝟙 zero_lt_one w ht hpair
    refine ⟨j.val,⟨j.property.1,j.property.2.2.1.trans htotal⟩,?_⟩
    intro i hi
    have hp : (𝟘 : R) < 𝟙 := by
        rw [← ofQ_zero (K := QStar),← ofQ_one (K := QStar)]
        exact ofQ_lt_ofQ zero_lt_one
    exact c105_unique_positive hi.1 (hi.2.symm ▸ hp) j.property.2.2.2

end LocalStar.Rootless
