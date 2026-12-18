import Phase3_0188.GenesisDRPSiblingRecord
import Phase3_0212.C109Clock

open CSR CRing TField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperFWriterSuppression

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale
local notation "g" => ffDRPSiblingSideSite
local notation "X" => ffDRPSiblingState
local notation "W" => ffDRPSiblingPrecursor
local notation "U" => fun p => p3daBinaryMode p [cnnaBinaryOne]
local notation "Y" => fun p => ffLateralOut p (g p)
local notation "d₁" => ffDRPSiblingMatchA
local notation "d₂" => ffDRPSiblingMatchB
local notation "A" => ffDRPSiblingWrite

def coeff (a b : F) : F := d₂*a + -(d₁*b)

def late (p : N) (a b : F) (n : TreeN) : H p :=
    cnnaMemory_iter p (ffDRPSiblingRecordRound p) (s n) (X p a b)

def store (p : N) (j : TreeN) (x : H p) : H p :=
    ffOutletRankReflection p 𝟙 (D p (U p) (Y p j)) x

theorem signal (p : N) (a b : F) : B p (W p) (X p a b) = coeff a b :=
  ff_drp_sibling_precursor_amplitude p a b

theorem base_right (p : N) : X p 𝟘 𝟙 = U p := by
  rw [ffDRPSiblingState,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
    omegaHaarCompletion_zero_add]

theorem overlap (p : N) : B p (W p) (U p) = -d₁ := by
  rw [← base_right,signal,coeff,mul_zero,mul_one,zero_add]

theorem competitor (p : N) (a b : F) : B p (U p) (X p a b) = b := by
  have hd : [cnnaBinaryOne] ≠ [p3daBinaryChild] := by
    intro he
    have hh := congrArg Child.idx (List.cons.inj he).1
    cases hh
  rw [ffDRPSiblingState,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,p3da_binary_mode_orth p _ _ hd,p3da_binary_mode_unit,
    mul_zero,mul_one,zero_add]

theorem bin_unit (p : N) (j : TreeN) : B p (Y p j) (Y p j) = 𝟙 :=
  (ff_buffer_arm_gram p (g p).node (g p).arity (g p).out).1 j

theorem bin_orth (p : N) (i j : TreeN) (h : i ≠ j) : B p (Y p i) (Y p j) = 𝟘 :=
  (ff_buffer_arm_gram p (g p).node (g p).arity (g p).out).2 i j h

theorem bin_project (p : N) (j : TreeN) (x : H p) :
    B p (Y p j) x = B p (Y p j) (P p (ffDRPSiblingRecordCut p) x) := by
  rw [← omegaHaarCompletion_reminimize_selfAdjoint]
  exact congrArg (fun v => B p v x) (ff_buffer_read_same p (g p).node (g p).arity (g p).out j).symm

theorem bin_dark (p : N) (j : TreeN) (a b : F) : B p (Y p j) (X p a b) = 𝟘 := by
  rw [bin_project,ff_drp_sibling_source_record_dark,omegaHaarCompletion_pair_zero_right]

theorem bin_right (p : N) (j : TreeN) : B p (Y p j) (U p) = 𝟘 := by
  rw [← base_right,bin_dark]

theorem earlier (p : N) (n : TreeN) (a b : F) :
    B p (Y p (s n)) (late p a b n) = coeff a b := by
  rw [late,bin_project,ff_drp_sibling_fixed_record,omegaHaarCompletion_pair_scale_right,
    bin_unit,mul_one,signal]

theorem bin_precursor (p : N) (j : TreeN) : B p (Y p j) (W p) = 𝟘 := by
  have hh := bin_project p j (late p 𝟙 𝟘 o)
  unfold late at hh
  rw [ff_drp_sibling_fixed_record,ff_drp_sibling_record_orbit,
    omegaHaarCompletion_pair_add_right,ffDRPSiblingRemainder,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    bin_dark,signal,coeff,mul_one,mul_zero,neg_zero,add_zero,zero_add] at hh
  have he := add_right_cancel (hh.trans (zero_add _).symm)
  apply TreeR.eq_zero_of_mul_eq_zero_of_ne ff_drp_sibling_match_nonzero.2
  rw [← neg_neg (d₂ * _),he,neg_zero]

theorem delayed_read (p : N) (a b : F) (n : TreeN) :
    B p (U p) (late p a b n) = b + coeff a b*d₁ := by
  rw [late,ff_drp_sibling_record_orbit,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (U p) (Y p _),
    bin_right,mul_zero,add_zero,ffDRPSiblingRemainder,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (U p) (W p),
    overlap,competitor,signal,mul_neg,neg_neg]

theorem store_norm (p : N) (j : TreeN) :
    𝟙 * B p (D p (U p) (Y p j)) (D p (U p) (Y p j)) = 𝟙 + 𝟙 :=
  ff_outlet_matched_reflection p 𝟙 _ _ (by rw [p3da_binary_mode_unit,one_mul])
    (by rw [p3da_binary_mode_unit,bin_unit]) (bin_right p j)

theorem store_laws (p : N) (j : TreeN) (x : H p) :
    store p j (store p j x) = x ∧ E p (store p j x) = E p x := by
  refine ⟨ff_outlet_rank_involutive p _ _ x (store_norm p j),?_⟩
  rw [← omegaHaarCompletion_pair_self,store,ff_outlet_rank_pair p _ _ _ _ (store_norm p j),
    omegaHaarCompletion_pair_self]

theorem store_read (p : N) (j : TreeN) (x : H p) : B p (Y p j) (store p j x) = B p (U p) x := by
  have he : store p j (U p) = Y p j :=
    ff_outlet_matched_swap p _ _ _ (by rw [p3da_binary_mode_unit,one_mul]) (bin_right p j)
  rw [← he]
  exact ff_outlet_rank_pair p _ _ _ _ (store_norm p j)

theorem store_safe (p : N) (i j : TreeN) (x : H p) (hne : i ≠ j) :
    B p (Y p i) (store p j x) = B p (Y p i) x := by
  rw [store,ff_outlet_rank_adjoint,ff_outlet_rank_pass p _ _ _ (by
    rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_difference_right,
      bin_right,bin_orth p _ _ hne,neg_zero,zero_add])]

theorem forward (p : N) (a b : F) (n : TreeN) :
    B p (Y p (s n)) (store p o (late p a b n)) = coeff a b ∧
    B p (Y p o) (store p o (late p a b n)) = b + coeff a b*d₁ ∧
    B p (Y p o) (store p o (X p a b)) = b := by
  rw [store_safe p (s n) o _ (fun h => nomatch h),earlier,store_read,delayed_read,
    store_read,competitor]
  exact ⟨rfl,rfl,rfl⟩

theorem first_read (p : N) (x : H p) : B p (Y p o) (A p x) = B p (W p) x := by
  have he : A p (W p) = Y p o :=
    ff_outlet_matched_swap p _ _ _ (by rw [ff_drp_sibling_precursor_unit,one_mul]) (bin_precursor p o)
  have hn := ff_outlet_matched_reflection p (𝟙 : F) (W p) (Y p o)
    (by rw [ff_drp_sibling_precursor_unit,one_mul])
    (by rw [ff_drp_sibling_precursor_unit,bin_unit]) (bin_precursor p o)
  rw [← he]
  exact ff_outlet_rank_pair p _ _ _ _ hn

theorem reverse_order (p : N) (a b : F) (n : TreeN) :
    B p (Y p (s n)) (A p (store p (s n) (X p a b))) = b ∧
    B p (Y p o) (A p (store p (s n) (X p a b))) = d₂*a ∧
    B p (Y p o) (A p (X p a b)) = coeff a b := by
  rw [first_read,first_read,signal]
  constructor
  · rw [ffDRPSiblingWrite,ff_outlet_rank_adjoint,ff_outlet_rank_pass p _ _ _ (by
      rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_difference_right,
        bin_precursor,bin_orth p (s n) o (fun h => nomatch h),neg_zero,zero_add]),store_read,competitor]
  · refine ⟨?_,rfl⟩
    rw [store,ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p (W p) (Y p _),
      bin_precursor,bin_dark,competitor,signal,overlap,coeff,neg_zero,add_zero,add_zero,
      one_mul,mul_neg,neg_neg,mul_comm b d₁,add_assoc,neg_add_cancel,add_zero]

theorem fresh (p : N) (a b : F) (n : TreeN) :
    B p (Y p o) (late p a b n) = 𝟘 := by
  rw [late,bin_project,ff_drp_sibling_fixed_record,omegaHaarCompletion_pair_scale_right,
    bin_orth p o (s n) (fun h => nomatch h),mul_zero]

theorem depleted (p : N) (a b : F) (n : TreeN) : B p (W p) (late p a b n) = 𝟘 := by
  rw [late,ff_drp_sibling_record_orbit,omegaHaarCompletion_pair_add_right,
    ffDRPSiblingRemainder,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,ff_drp_sibling_precursor_unit,mul_one,add_neg_cancel,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p (W p) (Y p _),
    bin_precursor,mul_zero,zero_add]

theorem transfer (p : N) (j : TreeN) (x : H p) (h : B p (Y p j) x = 𝟘) :
    B p (W p) (store p j x) = B p (W p) x + B p (U p) x*d₁ := by
  rw [store,ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p (W p) (Y p _),
    bin_precursor,h,overlap,neg_zero,add_zero,add_zero,one_mul,mul_neg,neg_neg]

theorem return_signal (p : N) (a b : F) (n : TreeN) :
    B p (W p) (store p o (late p a b n)) = (b + coeff a b*d₁)*d₁ ∧
    (B p (W p) (store p o (late p a b n)) = 𝟘 ↔ B p (Y p o) (store p o (late p a b n)) = 𝟘) := by
  rw [transfer p _ _ (fresh p a b n),depleted,zero_add,store_read,delayed_read]
  refine ⟨rfl,?_,?_⟩
  · intro h
    rw [mul_comm] at h
    exact TreeR.eq_zero_of_mul_eq_zero_of_ne ff_drp_sibling_match_nonzero.1 h
  · intro h
    rw [h,zero_mul]

theorem tune (q t : F) : coeff (q+d₁*t) (d₂*t) = d₂*q := by
  rw [coeff,left_distrib,← mul_assoc,← mul_assoc d₁ d₂,mul_comm d₁ d₂,
    add_assoc,add_neg_cancel,add_zero]

theorem exact_suppression (p : N) (n : TreeN) (q : F) (hq : q ≠ 𝟘) :
    let a := q + d₁*(-(q*d₁))
    let b := d₂*(-(q*d₁))
    B p (Y p o) (store p o (X p a b)) ≠ 𝟘 ∧
    B p (Y p (s n)) (store p o (late p a b n)) ≠ 𝟘 ∧
    B p (Y p o) (store p o (late p a b n)) = 𝟘 := by
  dsimp only
  rw [(forward p _ _ n).2.2,(forward p _ _ n).1,(forward p _ _ n).2.1,tune,mul_neg,
    mul_assoc d₂ q,neg_add_cancel]
  have h₁ := TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.2 hq
  refine ⟨?_,h₁,rfl⟩
  intro h
  have he := congrArg (fun z : F => -z) h
  rw [neg_neg,neg_zero,← mul_assoc] at he
  exact TreeR.mul_ne_zero' h₁ ff_drp_sibling_match_nonzero.1 he

theorem induced_response (p : N) (n : TreeN) (a : F) (ha : a ≠ 𝟘) :
    B p (Y p o) (store p o (X p a 𝟘)) = 𝟘 ∧
    B p (Y p (s n)) (store p o (late p a 𝟘 n)) ≠ 𝟘 ∧
    B p (Y p o) (store p o (late p a 𝟘 n)) ≠ 𝟘 ∧
    B p (W p) (store p o (late p a 𝟘 n)) ≠ 𝟘 := by
  rw [(return_signal p a 𝟘 n).1,(forward p a 𝟘 n).2.2,(forward p a 𝟘 n).1,
    (forward p a 𝟘 n).2.1,coeff,mul_zero,neg_zero,add_zero,zero_add]
  have h := TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.2 ha
  have hd := TreeR.mul_ne_zero' h ff_drp_sibling_match_nonzero.1
  exact ⟨rfl,h,hd,TreeR.mul_ne_zero' hd ff_drp_sibling_match_nonzero.1⟩

theorem reverse_suppression (p : N) (n : TreeN) (b : F) (hb : b ≠ 𝟘) :
    B p (Y p o) (A p (X p 𝟘 b)) ≠ 𝟘 ∧
    B p (Y p (s n)) (A p (store p (s n) (X p 𝟘 b))) ≠ 𝟘 ∧
    B p (Y p o) (A p (store p (s n) (X p 𝟘 b))) = 𝟘 := by
  rw [(reverse_order p 𝟘 b n).2.2,(reverse_order p 𝟘 b n).1,
    (reverse_order p 𝟘 b n).2.1,coeff,mul_zero,zero_add]
  refine ⟨?_,hb,rfl⟩
  intro h
  have he := congrArg (fun z : F => -z) h
  rw [neg_neg,neg_zero] at he
  exact TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.1 hb he

def mode (p : N) (t : Bool) : H p := if t then U p else W p

def stroke (p : N) (t : Bool) (j : TreeN) (x : H p) : H p :=
    ffOutletRankReflection p 𝟙 (D p (mode p t) (Y p j)) x

def parity : TreeN → Bool
  | .zero => false
  | .succ n => !(parity n)

def train (p : N) (a b : F) : TreeN → H p
  | .zero => X p a b
  | .succ n => stroke p (parity n) n (train p a b n)

def tap (p : N) (a b : F) (n : TreeN) : F :=
    B p (mode p (parity n)) (train p a b n)

theorem bind_strokes (p : N) (x : H p) (j : TreeN) :
    stroke p false o x = A p x ∧ stroke p true j x = store p j x := ⟨rfl,rfl⟩

theorem mode_props (p : N) (t : Bool) (j : TreeN) :
    B p (mode p t) (mode p t) = 𝟙 ∧ B p (Y p j) (mode p t) = 𝟘 ∧
    B p (mode p (!t)) (mode p t) = -d₁ := by
  cases t
  · exact ⟨ff_drp_sibling_precursor_unit p,bin_precursor p j,
      (omegaHaarCompletion_pair_comm p _ _).trans (overlap p)⟩
  · exact ⟨p3da_binary_mode_unit p _,bin_right p j,overlap p⟩

theorem stroke_laws (p : N) (t : Bool) (j : TreeN) (x : H p) :
    stroke p t j (stroke p t j x) = x ∧ E p (stroke p t j x) = E p x ∧
    B p (Y p j) (stroke p t j x) = B p (mode p t) x ∧
    B p (mode p t) (stroke p t j x) = B p (Y p j) x := by
  obtain ⟨hu,hv,_⟩ := mode_props p t j
  have hn := ff_outlet_matched_reflection p (𝟙 : F) (mode p t) (Y p j)
    (by rw [hu,one_mul]) (by rw [hu,bin_unit]) hv
  have he : stroke p t j (mode p t) = Y p j :=
    ff_outlet_matched_swap p _ _ _ (by rw [hu,one_mul]) hv
  refine ⟨ff_outlet_rank_involutive p _ _ x hn,?_,?_,?_⟩
  · rw [← omegaHaarCompletion_pair_self,stroke,ff_outlet_rank_pair p _ _ _ _ hn,
      omegaHaarCompletion_pair_self]
  · rw [← he]
    exact ff_outlet_rank_pair p _ _ _ _ hn
  · rw [stroke,ff_outlet_rank_adjoint]
    exact congrArg (fun v => B p v x) he

theorem stroke_pass (p : N) (t : Bool) (i j : TreeN) (x : H p) (h : i ≠ j) :
    B p (Y p i) (stroke p t j x) = B p (Y p i) x := by
  rw [stroke,ff_outlet_rank_adjoint,ff_outlet_rank_pass p _ _ _ (by
    rw [omegaHaarCompletion_pair_comm,omegaHaarCompletion_pair_difference_right,
      (mode_props p t i).2.1,bin_orth p _ _ h,neg_zero,zero_add])]

theorem stroke_cross (p : N) (t : Bool) (j : TreeN) (x : H p) (h : B p (Y p j) x = 𝟘) :
    B p (mode p (!t)) (stroke p t j x) = B p (mode p (!t)) x + B p (mode p t) x*d₁ := by
  rw [stroke,ffOutletRankReflection,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_comm p (mode p (!t)) (Y p _),
    (mode_props p (!t) j).2.1,h,(mode_props p t j).2.2,neg_zero,add_zero,add_zero,one_mul,mul_neg,neg_neg]

theorem train_fresh (p : N) (a b : F) (n j : TreeN) (hn : TreeN.PathLE n j) :
    B p (Y p j) (train p a b n) = 𝟘 := by
  induction n with
  | nil => exact bin_dark p j a b
  | cons d n ih =>
    cases d
    have hl := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) hn
    rw [train,stroke_pass p _ j n _ (Ne.symm (TreeN.ne_of_lt hl))]
    exact ih (TreeN.le_of_lt hl)

theorem train_step (p : N) (a b : F) (n : TreeN) : train p a b (s n) = stroke p (parity n) n (train p a b n) := rfl
theorem parity_step (n : TreeN) : parity (s n) = !(parity n) := rfl

theorem train_clear (p : N) (a b : F) (n : TreeN) :
    B p (mode p (parity n)) (train p a b (s n)) = 𝟘 := by
  rw [train_step,(stroke_laws p _ _ _).2.2.2,train_fresh p a b n n (TreeN.le_refl n)]

theorem tap_law (p : N) (a b : F) (n : TreeN) :
    tap p a b o = coeff a b ∧ tap p a b (s o) = b + coeff a b*d₁ ∧
    tap p a b (s (s n)) = tap p a b (s n)*d₁ := by
  refine ⟨signal p a b,?_,?_⟩
  · rw [tap,train_step,parity_step,stroke_cross p _ _ _ (train_fresh p a b o o (TreeN.le_refl o))]
    change B p (U p) (X p a b) + B p (W p) (X p a b)*d₁ = _
    rw [competitor,signal]
  · rw [tap,train_step,parity_step,stroke_cross p _ _ _ (train_fresh p _ _ _ _ (TreeN.le_refl _)),
      parity_step,Bool.not_not,train_clear,zero_add]
    rfl

theorem train_protected (p : N) (a b : F) (j n : TreeN) (h : TreeN.PathLT j n) :
    B p (Y p j) (train p a b n) = tap p a b j := by
  induction n with
  | nil => exact False.elim (TreeN.not_lt_zero _ h)
  | cons d n ih =>
    cases d
    rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with he | hl
    · subst j
      erw [train_step,(stroke_laws p _ _ _).2.2.1]
      rfl
    · erw [train_step,stroke_pass p _ _ _ _ (TreeN.ne_of_lt hl),ih hl]

theorem train_energy (p : N) (a b : F) (n : TreeN) :
    E p (train p a b n) = E p (X p a b) := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    erw [train_step,(stroke_laws p _ _ _).2.1,ih]

theorem all_later_or_none (p : N) (a b : F) (j n : TreeN) (h : TreeN.PathLT (s j) n) :
    B p (Y p (s j)) (train p a b n) = 𝟘 ↔ b + coeff a b*d₁ = 𝟘 := by
  erw [train_protected p a b _ n h]
  clear h
  induction j with
  | nil => erw [(tap_law p a b o).2.1]
  | cons d j ih =>
    cases d
    erw [(tap_law p a b j).2.2,← ih]
    constructor
    · erw [mul_comm]
      exact TreeR.eq_zero_of_mul_eq_zero_of_ne ff_drp_sibling_match_nonzero.1
    · intro he
      erw [he,zero_mul]

theorem all_occupied (p : N) (a : F) (ha : a ≠ 𝟘) (j n : TreeN) (h : TreeN.PathLT j n) :
    E p (S p (B p (Y p j) (train p a 𝟘 n)) (Y p j)) ≠ 𝟘 := by
  have hn : B p (Y p j) (train p a 𝟘 n) ≠ 𝟘 := by
    cases j with
    | nil =>
      erw [train_protected p a 𝟘 _ n h,(tap_law p a 𝟘 o).1,coeff,mul_zero,neg_zero,add_zero]
      exact TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.2 ha
    | cons d j =>
      cases d
      intro he
      have hh := (all_later_or_none p a 𝟘 j n h).1 he
      rw [coeff,mul_zero,neg_zero,add_zero,zero_add] at hh
      exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' ff_drp_sibling_match_nonzero.2 ha)
        ff_drp_sibling_match_nonzero.1 hh
  rw [omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,bin_unit,mul_one]
  exact TreeR.mul_ne_zero' hn hn

theorem all_suppressed (p : N) (q : F) (j n : TreeN) (h : TreeN.PathLT (s j) n) :
    B p (Y p (s j)) (train p (q+d₁*(-(q*d₁))) (d₂*(-(q*d₁))) n) = 𝟘 := by
  rw [all_later_or_none p _ _ j n h,tune,mul_neg,mul_assoc d₂ q,neg_add_cancel]

theorem calibrated_coefficients :
    let two := omegaRealTwo
    let three := two + 𝟙
    (three*three*two)*d₁ = 𝟙 ∧ three*d₂ = two := by
  dsimp only
  let k := TreeR.ofQ (r248CEnergy o TreeN.two)
  have he : (omegaRealTwo+𝟙) * (omegaRealTwo*k) = 𝟙 := by
    rw [← mul_assoc]
    change ((ofQ (𝟙 : QStar)+ofQ (𝟙 : QStar)+ofQ (𝟙 : QStar))*
      (ofQ (𝟙 : QStar)+ofQ (𝟙 : QStar)))*ofQ (r248CEnergy o TreeN.two) = _
    rw [← ofQ_add,← ofQ_add,← ofQ_mul,← ofQ_mul,ff_six_k,ofQ_one]
  constructor
  · change ((omegaRealTwo+𝟙)*(omegaRealTwo+𝟙)*omegaRealTwo)*(omegaRealTwo*k*k) = 𝟙
    calc
      _ = ((omegaRealTwo+𝟙)*(omegaRealTwo*k))*((omegaRealTwo+𝟙)*(omegaRealTwo*k)) := by
        simp only [mul_assoc,mul_comm,mul_left_comm]
      _ = _ := by rw [he,one_mul]
  · change (omegaRealTwo+𝟙)*(𝟙 + -(omegaRealTwo*k)) = _
    rw [left_distrib,mul_one,mul_neg,he,add_assoc,add_neg_cancel,add_zero]

def afterA (p : N) (a b : F) (n : TreeN) : F :=
    B p (Y p o) (store p o (late p a b n))

def afterB (p : N) (a b : F) (n : TreeN) : F :=
    B p (Y p o) (A p (store p (s n) (X p a b)))

theorem order_pair (p : N) (a b : F) (n : TreeN) :
    afterA p a b n = b + d₁*coeff a b ∧ afterB p a b n = coeff a b + d₁*b := by
  rw [afterA,afterB,(forward p a b n).2.1,(reverse_order p a b n).2.1,mul_comm (coeff a b)]
  exact ⟨rfl,by rw [coeff,add_assoc,neg_add_cancel,add_zero]⟩

theorem order_identity (p : N) (a b : F) (n m : TreeN) :
    let u := coeff a b
    let h := 𝟙 + -d₁
    afterA p a b n * afterA p a b n + afterB p a b m * afterB p a b m =
      h*h*(u*u+b*b)+(d₁+d₁)*((u+b)*(u+b)) := by
  dsimp only
  rw [(order_pair p a b n).1,(order_pair p a b m).2]
  let i := PE.var o
  let j := PE.var TreeN.one
  let d := PE.var TreeN.two
  exact polyCheck_sound (lookup [coeff a b,b,d₁]) (show polyCheck
    ((j+d*i)*(j+d*i)+(i+d*j)*(i+d*j))
    ((PE.one + -d)*(PE.one + -d)*(i*i+j*j)+(d+d)*((i+j)*(i+j))) = true from by decide +kernel)

theorem overlap_positive : 𝟘 < d₁ := by
  have ht := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
  rw [zero_add] at ht
  have ht' : 𝟘 < omegaRealTwo := TreeR.lt_trans TreeR.zero_lt_one ht
  have h3 := c109_pos_add (TreeR.le_of_lt ht') TreeR.zero_lt_one
  apply c109_pos_of_mul_pos (TreeR.mul_pos (TreeR.mul_pos h3 h3) ht')
  rw [mul_comm d₁,calibrated_coefficients.1]
  exact TreeR.zero_lt_one

theorem order_floor (p : N) (a b : F) (n m : TreeN) :
    (𝟙 + -d₁)*(𝟙 + -d₁)*(coeff a b*coeff a b+b*b) ≤
      afterA p a b n * afterA p a b n + afterB p a b m * afterB p a b m := by
  rw [order_identity]
  have h := c109_mul_nonneg (c109_add_nonneg (TreeR.le_of_lt overlap_positive)
    (TreeR.le_of_lt overlap_positive)) (c109_mul_self_nonneg (coeff a b+b))
  have hr := TreeR.add_le_add_left ((𝟙 + -d₁)*(𝟙 + -d₁)*(coeff a b*coeff a b+b*b)) h
  rw [add_zero] at hr
  exact hr

theorem matched_order_suppression (p : N) (q : F) (n m : TreeN) :
    let a := q+d₁*(-q)
    let b := d₂*(-q)
    coeff a b = d₂*q ∧ b = -(d₂*q) ∧
    afterA p a b n = (𝟙 + -d₁)*b ∧ afterB p a b m = (𝟙 + -d₁)*coeff a b := by
  dsimp only
  rw [(order_pair p _ _ n).1,(order_pair p _ _ m).2,tune,mul_neg,
    right_distrib,one_mul,neg_mul,mul_neg,neg_neg,right_distrib,one_mul,neg_mul]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem residual_factor_ne : 𝟙 + -(d₁*d₁) ≠ 𝟘 := by
  let t := omegaRealTwo
  let r := t+𝟙
  let u := r*r*t
  have ht : 𝟙 < t := by
    have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hh
    exact hh
  have hr : 𝟙 < r := by
    have hh := TreeR.add_lt_add_right (𝟙 : F) (TreeR.lt_trans TreeR.zero_lt_one ht)
    rw [zero_add] at hh
    exact hh
  have hmul {x y : F} (hx : 𝟙 < x) (hy : 𝟙 < y) : 𝟙 < x*y := by
    have hh := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans TreeR.zero_lt_one hx) hy
    rw [mul_one] at hh
    exact TreeR.lt_trans hx hh
  have hu : 𝟙 < u := hmul (hmul hr hr) ht
  have hi : u*d₁ = 𝟙 := calibrated_coefficients.1
  intro h
  have he := congrArg (fun x : F => x + d₁*d₁) h
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
  have bad : u*u = 𝟙 := by
    calc
      _ = u*u*(d₁*d₁) := by rw [← he,mul_one]
      _ = 𝟙 := by rw [mul_mul_mul_comm u u,hi,one_mul]
  exact TreeR.ne_of_apart (Or.inl (hmul hu hu)) bad.symm

theorem no_double_cancellation (p : N) (a b : F) (n m : TreeN)
    (ha : afterA p a b n = 𝟘) (hb : afterB p a b m = 𝟘) :
    a = 𝟘 ∧ b = 𝟘 := by
  rw [afterB,(reverse_order p a b m).2.1] at hb
  have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne ff_drp_sibling_match_nonzero.2 hb
  rw [(order_pair p a b n).1,coeff,hz,mul_zero,zero_add,mul_neg,← mul_assoc] at ha
  have hs : b*(𝟙 + -(d₁*d₁)) = 𝟘 := by
    rw [mul_comm,right_distrib,one_mul,neg_mul]
    exact ha
  rw [mul_comm] at hs
  exact ⟨hz,TreeR.eq_zero_of_mul_eq_zero_of_ne residual_factor_ne hs⟩

end CNNA.PaperFWriterSuppression
