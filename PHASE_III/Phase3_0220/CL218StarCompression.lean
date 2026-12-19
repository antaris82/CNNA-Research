import Phase3_0212.SiblingDarkGram
import Phase3_0212.C103Frame
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): support source knowledge/reports/PAPER_H/local_global/StarCompressionDraft.lean bound by sha256 in the accepted candidate's support.tsv, body verbatim; integrated as native module Phase3_0220.CL218StarCompression.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.StarCompression
open SComplex PolyId

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "V" => ffMCSibV
local notation "Q" => r249Base
local notation "J" k => Child (r248Arity k)
local notation "All" k => Child.enum (r248Arity k)

def gain (k m : TreeN) : QStar :=
    inv (r249P k) * ((r249P m + -r249P k) * inv (r249M m))

def cut (p : N) (k m : TreeN) (i : J k) : OmegaHaarAnchorIndex :=
    r249Deep p k m [i]

def family (p : N) (k m : TreeN) (L : List (J k)) (z : H p) : H p :=
    p3bFiniteLinearSum p L (fun i => P p (cut p k m i) z) (fun _ => 𝟙)

def star (p : N) (k m : TreeN) : H p → H p :=
    family p k m (All k)

theorem one_column (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (i j : J k) :
    P p (Q p k) (P p (cut p k m i) (V p k j)) =
        S p (ofQ (r248CEnergy k m * r249Amplitude k j i.idx)) (V p k i) := by
    have h := r249_ancestor_action p k m hkm [] i [] (r249Amplitude k j) (r249_amp_balanced k j)
    have hi : r249Eta p k [i] = V p k i := by
        rw [r249_eta_cons]
        change A p (S p _ (Z p)) (V p k i) = _
        rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    change omegaHaarAngle p (Q p k) (cut p k m i) (V p k j) =
        S p (ofQ (r249Coeff k (r249Amplitude k j) i []) * ofQ (r248CEnergy k m))
            (r249Eta p k [i]) at h
    unfold omegaHaarAngle r249Coeff at h
    rw [r249_eval_fixed p k [] j,hi,← ofQ_mul] at h
    change P p (Q p k) (P p (cut p k m i) (V p k j)) =
        S p (ofQ ((r249Amplitude k j i.idx * (𝟙 : QStar)) * r248CEnergy k m)) (V p k i) at h
    rw [mul_one,mul_comm (r249Amplitude k j i.idx)] at h
    exact h

theorem gain_eq (k m : TreeN) :
    (r248CEnergy k m * inv (r249M k)) * r249P k = gain k m := by
    let x := (r249P m + -r249P k) * inv (r249M m)
    have hq : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
    have ht : r249M k ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) k
    change (((inv (r249P k)*inv (r249P k)) * (r249M k*x)) * inv (r249M k)) * r249P k =
        inv (r249P k) * x
    rw [mul_assoc (inv (r249P k)*inv (r249P k)) (r249M k*x),mul_right_comm (r249M k),
        mul_inv_cancel' ht,one_mul,mul_right_comm (inv (r249P k)*inv (r249P k)),
        mul_assoc (inv (r249P k)),inv_mul_cancel' hq,mul_one]

private theorem column_split (k m : TreeN) (i j : J k) :
    r248CEnergy k m * r249Amplitude k j i.idx =
       gain k m * pt j i + -(r248CEnergy k m * inv (r249M k)) := by
    have ha : r249Amplitude k j i.idx = inv (r249M k)*(r249P k*pt j i + -𝟙) := by
        by_cases he : i = j
        · subst i
          rw [r249_amp_selected,pt_self,mul_one,r249_p_minus_one,
              inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) k)]
        · rw [r249_amp_other k j i he,pt_ne he,mul_zero,zero_add,mul_neg,mul_one]
    rw [ha,← mul_assoc,left_distrib,← mul_assoc,gain_eq,mul_neg,mul_one]

theorem family_cons (p : N) (k m : TreeN) (i : J k) (L : List (J k)) (x : H p) :
    family p k m (i::L) x = A p (P p (cut p k m i) x) (family p k m L x) := by
    change A p (S p 𝟙 (P p (cut p k m i) x)) (family p k m L x) = _
    rw [omegaHaarCompletion_scale_one]

theorem family_column (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (L : List (J k)) (j : J k) :
    P p (Q p k) (family p k m L (V p k j)) =
        ffMCSiblingChart p k L (fun i => r248CEnergy k m * r249Amplitude k j i.idx) := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons i L ih =>
        rw [family_cons,omegaHaarCompletion_reminimize_add,one_column p k m hkm,ih]
        rfl

theorem full_column (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (j : J k) :
    P p (Q p k) (star p k m (V p k j)) = S p (ofQ (gain k m)) (V p k j) := by
    have hs : (fun i : J k => r248CEnergy k m * r249Amplitude k j i.idx) =
        (fun i => gain k m * pt j i + -(r248CEnergy k m * inv (r249M k))) :=
        funext (fun i => column_split k m i j)
    unfold star
    rw [family_column p k m hkm,hs,c103_chart_translate p k _ (fun i => gain k m * pt j i),
        c103_full_collective_zero,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold ffMCSiblingChart
    rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_scale_right]
    simp only [ofQ_mul,mul_assoc]
    rw [sumRL_mul_left,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j)]

theorem family_pair (p : N) (k m : TreeN) (L : List (J k)) (x y : H p) :
    B p (family p k m L x) y = B p x (family p k m L y) := by
    induction L with
    | nil =>
      exact (omegaHaarCompletion_pair_zero_left p y).trans
        (omegaHaarCompletion_pair_zero_right p x).symm
    | cons i L ih =>
      rw [family_cons,family_cons,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_reminimize_selfAdjoint,ih]

theorem star_pair (p : N) (k m : TreeN) (x y : H p) :
    B p (star p k m x) y = B p x (star p k m y) :=
    family_pair p k m (All k) x y

private theorem disjoint (p : N) (k m : TreeN) (i j : J k) (h : i ≠ j) :
    R251EdgeDisjoint (cut p k m i) (cut p k m j) :=
  p3gp_sibling_disjoint p m m i.idx j.idx (fun h' => h (Child.ext h'))

private theorem absent (p : N) (k m : TreeN) (i : J k) (L : List (J k)) (x : H p)
    (h : ¬ InL i L) : P p (cut p k m i) (family p k m L x) = Z p := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons j L ih =>
      rw [family_cons,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (disjoint p k m i j
          (fun hij => h (Or.inl hij))),ih (fun hi => h (Or.inr hi)),omegaHaarCompletion_zero_add]

theorem present (p : N) (k m : TreeN) (i : J k) (L : List (J k)) (x : H p)
    (hn : NodupL L) (hi : InL i L) : P p (cut p k m i) (family p k m L x) = P p (cut p k m i) x := by
    induction L with
    | nil => exact False.elim hi
    | cons j L ih =>
      change (¬ InL j L) ∧ NodupL L at hn
      rcases hi with h | h
      · subst j
        rw [family_cons,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
            absent p k m i L x hn.1,omegaHaarCompletion_add_zero]
      · have hij : i ≠ j := fun h' => hn.1 (h' ▸ h)
        rw [family_cons,omegaHaarCompletion_reminimize_add,
          omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (disjoint p k m i j hij),
          ih hn.2 h,omegaHaarCompletion_zero_add]

theorem star_idem (p : N) (k m : TreeN) (x : H p) :
    star p k m (star p k m x) = star p k m x := by
    have h : (fun i => P p (cut p k m i) (star p k m x)) =
        (fun i => P p (cut p k m i) x) :=
      funext (fun i => present p k m i _ x (Child.nodup_enum _) (Child.mem_enum _ i))
    change p3bFiniteLinearSum p (All k) (fun i => P p (cut p k m i) (star p k m x)) (fun _ => 𝟙) = _
    rw [h]
    rfl

def visible (p : N) (k : TreeN) (f : (J k) → F) : H p := p3bFiniteLinearSum p (All k) (V p k) f

theorem visible_fixed (p : N) (k : TreeN) (f : (J k) → F) :
    P p (Q p k) (visible p k f) = visible p k f := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold visible
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,
      p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
    apply sumRL_congr
    intro i _
    rw [omegaHaarCompletion_reminimize_selfAdjoint]
    exact congrArg (fun x => f i * B p z x) (r249_eval_fixed p k [] i)

theorem compression (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) :
    P p (Q p k) (star p k m (visible p k f)) = S p (ofQ (gain k m)) (visible p k f) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold visible
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,← star_pair,
        omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,
        ← sumRL_mul_left]
    apply sumRL_congr
    intro i _
    rw [star_pair,omegaHaarCompletion_reminimize_selfAdjoint,full_column p k m hkm,
        omegaHaarCompletion_pair_scale_right,← mul_assoc,mul_comm (f i),mul_assoc]

theorem shadow_pair (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f g : (J k) → F) :
    B p (visible p k f) (star p k m (visible p k g)) =
        ofQ (gain k m) * B p (visible p k f) (visible p k g) := by
    rw [← visible_fixed p k f,omegaHaarCompletion_reminimize_selfAdjoint,compression p k m hkm,
      omegaHaarCompletion_pair_scale_right,visible_fixed]

def detail (p : N) (k m : TreeN) (f : (J k) → F) : H p :=
    D p (S p (ofQ (gain k m)) (visible p k f)) (star p k m (visible p k f))

theorem detail_zero (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) :
    P p (Q p k) (detail p k m f) = Z p := by
    unfold detail
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        visible_fixed,compression p k m hkm]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem detail_cross (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f g : (J k) → F) :
    B p (visible p k f) (detail p k m g) = 𝟘 := by
    rw [← visible_fixed p k f,omegaHaarCompletion_reminimize_selfAdjoint,
      detail_zero p k m hkm,omegaHaarCompletion_pair_zero_right]

theorem detail_pair (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f g : (J k) → F) :
    B p (detail p k m f) (detail p k m g) =
        (ofQ (gain k m)*(𝟙 + -ofQ (gain k m))) * B p (visible p k f) (visible p k g) := by
    have hx := detail_cross p k m hkm f g
    unfold detail at hx ⊢
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      hx,mul_zero,zero_add,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right,star_pair,star_pair,star_idem,shadow_pair p k m hkm,
      neg_add,neg_neg,add_comm,left_distrib,mul_one,mul_neg,right_distrib,neg_mul,mul_assoc]

theorem gain_bound (k m : TreeN) (hkm : TreeN.PathLT k m) :
    (𝟘 : QStar) < gain k m ∧ gain k m < inv (r249P k) := by
    have hs {i j : TreeN} (h : TreeN.PathLT i j) : TreeN.PathLT (TreeN.succ i) (TreeN.succ j) :=
        TreeN.lt_succ_of_le (TreeN.succ_le_of_lt h)
    have hq : (𝟙 : QStar) < r249P k := by
        rw [← TOField.natCast_one]
        exact TOField.natCast_lt (hs (TreeN.zero_lt_succ k))
    have hqi := TOField.inv_pos (TOField.lt_trans TOField.zero_lt_one hq)
    have hmi := TOField.inv_pos (TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ m))
    have hp : r249P k < r249P m := TOField.natCast_lt (hs (hs hkm))
    have hd := TOField.add_lt_add_left (-(r249P k)) hp
    rw [neg_add_cancel,add_comm] at hd
    refine ⟨TOField.mul_pos hqi (TOField.mul_pos hd hmi),?_⟩
    have h₁ := TOField.add_lt_add_left (r249P m) (TOField.neg_lt_neg hq)
    rw [r249_p_minus_one] at h₁
    have h₂ := TOField.mul_lt_mul_of_pos_right hmi h₁
    rw [mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) m)] at h₂
    have h₃ := TOField.mul_lt_mul_of_pos_left hqi h₂
    rw [mul_one] at h₃
    exact h₃

theorem strict_gain (k m : TreeN) (hkm : TreeN.PathLT k m) :
    (𝟘 : QStar) < gain k m ∧ gain k m < 𝟙 := by
    obtain ⟨h₁,h₃⟩ := gain_bound k m hkm
    refine ⟨h₁,?_⟩
    have hq : (𝟙 : QStar) < r249P k := by
        rw [← TOField.natCast_one]
        exact TOField.natCast_lt (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ k)))
    have h₄ := TOField.inv_lt_inv TOField.zero_lt_one hq
    rw [TOField.inv_one] at h₄
    exact TOField.lt_trans h₃ h₄

def defect (k m : TreeN) : QStar := gain k m * (𝟙 + -gain k m)

def normalizer (k m : TreeN) : F := r84C_sqrtR (ofQ (inv (defect k m)))

theorem normalizes (k m : TreeN) (hkm : TreeN.PathLT k m) :
    (normalizer k m * normalizer k m) * (ofQ (gain k m)*(𝟙 + -ofQ (gain k m))) = 𝟙 := by
    have hg := strict_gain k m hkm
    have h := TOField.add_lt_add_left (-(gain k m)) hg.2
    rw [neg_add_cancel,add_comm] at h
    have hp : (𝟘 : QStar) < defect k m := TOField.mul_pos hg.1 h
    have hn : (𝟘 : F) ≤ ofQ (inv (defect k m)) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos hp))
    have he : ofQ (gain k m)*(𝟙 + -ofQ (gain k m)) = ofQ (defect k m) := by
        unfold defect
        rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]
    unfold normalizer
    rw [r84C_sqrtR_square _ hn,he,← ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos hp),ofQ_one]

def transfer (p : N) (k m : TreeN) (f : (J k) → F) : H p :=
    S p (normalizer k m) (detail p k m f)

theorem transfer_zero (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F) :
    P p (Q p k) (transfer p k m f) = Z p := by
    unfold transfer
    rw [omegaHaarCompletion_reminimize_scale,detail_zero p k m (TreeN.le_of_lt hkm),
        omegaHaarCompletion_scale_zeroVector]

theorem transfer_isometry (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f g : (J k) → F) :
    B p (transfer p k m f) (transfer p k m g) = B p (visible p k f) (visible p k g) := by
    unfold transfer
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        detail_pair p k m (TreeN.le_of_lt hkm),← mul_assoc,← mul_assoc,normalizes k m hkm,one_mul]

theorem transfer_congr (p : N) (k m : TreeN) (f g : (J k) → F)
    (h : visible p k f = visible p k g) : transfer p k m f = transfer p k m g := by
    unfold transfer detail
    rw [h]

def outer (p : N) (m c : TreeN) : OmegaHaarAnchorIndex := ⟨omegaStep o p c,m⟩

private theorem outer_disjoint (p : N) (k m c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity k)) :
    R251EdgeDisjoint (Q p k) (outer p m c) := by
    apply r251_disjoint_of_no_reach
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      have hh := omegaDescend_word_injective o p (ArityEmbedding.wordOmega w) [c] hw
      cases w with
      | nil => cases hh
      | cons d w =>
        change d.idx :: ArityEmbedding.wordOmega w = [c] at hh
        exact hc ((List.cons.inj hh).1 ▸ d.lt)
    · intro h
      obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp h
      have hh : omegaDescend o p (appL (ArityEmbedding.wordOmega w) [c]) = omegaDescend o p [] := by
        rw [omegaDescend_appL_words]
        exact hw
      have he := omegaDescend_word_injective o p _ _ hh
      rw [p3wl_appL_eq_append] at he
      have he' : [c] = ([] : List TreeN) := (List.append_eq_nil_iff.mp he).2
      cases he'

theorem outer_zero (p : N) (k m c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity k)) (x : H p) :
    P p (Q p k) (P p (outer p m c) x) = Z p ∧ P p (outer p m c) (P p (Q p k) x) = Z p := by
    have h := outer_disjoint p k m c hc
    exact ⟨omegaHaarCompletion_reminimize_disjoint_zero p _ _ x h,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (fun e => Or.symm (h e))⟩

def extras (p : N) (m : TreeN) (L : List TreeN) (x : H p) : H p :=
    p3bFiniteLinearSum p L (fun c => P p (outer p m c) x) (fun _ => 𝟙)

theorem extras_zero (p : N) (k m : TreeN) (L : List TreeN)
    (h : ∀ c, InL c L → ¬ TreeN.PathLT c (r248Arity k)) (x : H p) :
    P p (Q p k) (extras p m L x) = Z p ∧ extras p m L (P p (Q p k) x) = Z p := by
    induction L with
    | nil => exact ⟨omegaHaarCompletion_reminimize_zero p _,rfl⟩
    | cons i L ih =>
      have he (y : H p) : extras p m (i::L) y = A p (P p (outer p m i) y) (extras p m L y) := by
        change A p (S p 𝟙 (P p (outer p m i) y)) (extras p m L y) = _
        rw [omegaHaarCompletion_scale_one]
      obtain ⟨h₁,h₂⟩ := outer_zero p k m i (h i (Or.inl rfl)) x
      obtain ⟨h₃,h₄⟩ := ih (fun c hc => h c (Or.inr hc))
      rw [he,he,omegaHaarCompletion_reminimize_add,h₁,h₂,h₃,h₄,omegaHaarCompletion_zero_add]
      exact ⟨rfl,rfl⟩

theorem extended_compression (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (L : List TreeN)
    (h : ∀ c, InL c L → ¬ TreeN.PathLT c (r248Arity k)) (f : (J k) → F) :
    P p (Q p k) (A p (star p k m (visible p k f)) (extras p m L (visible p k f))) =
        S p (ofQ (gain k m)) (visible p k f) := by
    rw [omegaHaarCompletion_reminimize_add,(extras_zero p k m L h _).1,
        omegaHaarCompletion_add_zero,compression p k m hkm]

theorem single_rank (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (i j : J k) :
    P p (cut p k m i) (V p k j) =
        S p (ofQ (r249Amplitude k j i.idx)) (P p (cut p k m i) (V p k i)) := by
    let x := D p (V p k j) (S p (ofQ (r249Amplitude k j i.idx)) (V p k i))
    have hx : P p (Q p k) x = x := by
        unfold x
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale]
        have hf (l : J k) : P p (Q p k) (V p k l) = V p k l := r249_eval_fixed p k [] l
        rw [hf,hf]
    have hz : P p (Q p k) (P p (cut p k m i) x) = Z p := by
        unfold x
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
          one_column p k m hkm,one_column p k m hkm,r249_amp_selected,mul_one,
          omegaHaarCompletion_scale_mul,← ofQ_mul,mul_comm (r249Amplitude k j i.idx)]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hc : P p (cut p k m i) x = Z p := by
        apply (omegaHaarCompletion_pair_definite p _).mp
        rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
        calc
            _ = B p (P p (Q p k) x) (P p (cut p k m i) x) := congrArg (fun y => B p y _) hx.symm
            _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]
    unfold x at hc
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale] at hc
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp hc

theorem star_detail (p : N) (k m : TreeN) (f : (J k) → F) :
    star p k m (detail p k m f) =
        S p (ofQ (gain k m) + -𝟙) (star p k m (visible p k f)) := by
    apply omegaHaarCompletion_pair_ext p
    intro x
    unfold detail
    rw [← star_pair,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      star_pair,star_pair,star_idem,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul,one_mul]

theorem star_transfer (p : N) (k m : TreeN) (f : (J k) → F) :
    star p k m (transfer p k m f) =
        S p (normalizer k m * (ofQ (gain k m) + -𝟙)) (star p k m (visible p k f)) := by
    apply omegaHaarCompletion_pair_ext p
    intro x
    unfold transfer
    rw [← star_pair,omegaHaarCompletion_pair_scale_right,star_pair,star_detail,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,mul_assoc]

theorem detail_nonzero (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F)
    (hf : visible p k f ≠ Z p) : B p (detail p k m f) (detail p k m f) ≠ 𝟘 := by
    intro h
    have hz := (omegaHaarCompletion_pair_definite p _).mp h
    have ht := transfer_isometry p k m hkm f f
    unfold transfer at ht
    rw [hz,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_pair_zero_left] at ht
    exact hf ((omegaHaarCompletion_pair_definite p _).mp ht.symm)

theorem exchange (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) :
    B p (visible p k f) (star p k m (detail p k m f)) =
        -B p (detail p k m f) (detail p k m f) := by
    have hc := detail_cross p k m hkm f f
    unfold detail at hc ⊢
    rw [← star_pair,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      hc,mul_zero,zero_add,neg_neg]

theorem no_closed_star (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F)
    (hf : visible p k f ≠ Z p) (L : H p → H p) :
    ¬ ∀ x, P p (Q p k) (star p k m x) = L (P p (Q p k) x) := by
    intro h
    have hx := h (detail p k m f)
    rw [detail_zero p k m (TreeN.le_of_lt hkm),← omegaHaarCompletion_reminimize_zero p (Q p k),← h (Z p)] at hx
    have ht := congrArg (fun y => B p (visible p k f) y) hx
    change B p (visible p k f) (P p (Q p k) (star p k m (detail p k m f))) =
        B p (visible p k f) (P p (Q p k) (star p k m (Z p))) at ht
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,visible_fixed,exchange p k m (TreeN.le_of_lt hkm),
      ← omegaHaarCompletion_reminimize_selfAdjoint,← star_pair,omegaHaarCompletion_pair_zero_right] at ht
    exact detail_nonzero p k m hkm f hf (by rw [← neg_neg (B p _ _),ht,neg_zero])

theorem witness (p : N) (k : TreeN) : ∃ f : (J k) → F, visible p k f ≠ Z p := by
    let j : J k := Child.first (TreeN.zero_lt_succ _)
    let f : (J k) → F := fun i => ofQ (pt j i)
    have hv : visible p k f = V p k j := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        unfold visible f
        rw [p3b_finite_linear_sum_pair,sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j)]
    refine ⟨f,?_⟩
    intro hz
    have hu : B p (V p k j) (V p k j) = 𝟙 := r249_eval_unit p k [] j
    rw [← hv,hz,omegaHaarCompletion_pair_zero_left] at hu
    exact LocalStar.ne_zero_of_pos (TOField.zero_lt_one (K := QStar))
      (ofQ_injective (by rw [ofQ_zero,ofQ_one,hu]))

def turn (p : N) (k m : TreeN) (x : H p) : H p :=
    omegaHaarCompletion_reflection p (Q p k) (D p (S p omegaRealTwo (star p k m x)) x)

theorem turn_visible (p : N) (k m : TreeN) (f : (J k) → F) (x : H p) :
    B p (visible p k f) (turn p k m x) =
        omegaRealTwo * B p (visible p k f) (star p k m x) + -B p (visible p k f) x := by
    unfold turn
    rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      visible_fixed,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem turn_detail (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) (x : H p) :
    B p (detail p k m f) (turn p k m x) =
        -(omegaRealTwo * B p (detail p k m f) (star p k m x) + -B p (detail p k m f) x) := by
    unfold turn
    rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      detail_zero p k m hkm,omegaHaarCompletion_pair_zero_left,mul_zero,zero_add,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem pullback (p : N) (k m : TreeN) (f : (J k) → F) (x : H p) :
    B p (visible p k f) (star p k m x) =
        ofQ (gain k m) * B p (visible p k f) x + -B p (detail p k m f) x := by
    unfold detail
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,star_pair,
        neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem squared_read (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) :
    B p (visible p k f) (turn p k m (turn p k m (detail p k m f))) =
        ofQ (((𝟙+𝟙)*(𝟙+𝟙)) * (𝟙 + -((𝟙+𝟙)*gain k m))) *
            B p (detail p k m f) (detail p k m f) := by
    have he : B p (detail p k m f) (star p k m (visible p k f)) =
        -B p (detail p k m f) (detail p k m f) := by
        rw [omegaHaarCompletion_pair_comm,star_pair,exchange p k m hkm]
    rw [turn_visible,pullback,turn_visible,turn_detail p k m hkm,exchange p k m hkm,
      detail_cross p k m hkm,star_detail,omegaHaarCompletion_pair_scale_right,he]
    simp only [ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]
    let t := PE.one + PE.one
    let μ := PE.var o
    let d := PE.var TreeN.one
    have hc : polyCheck
      (t * (μ * (t * (-d) + -PE.zero) + -(-(t * ((μ + -PE.one)*(-d)) + -d))) + -(t * (-d) + -PE.zero))
      (((t*t) * (PE.one + -(t*μ))) * d) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [ofQ (gain k m),B p (detail p k m f) (detail p k m f)]) hc

theorem twice_lt_one (k m : TreeN) (hkm : TreeN.PathLT k m) :
    (𝟙+𝟙)*gain k m < 𝟙 := by
    obtain ⟨h₀,h₁⟩ := gain_bound k m hkm
    have hq : (𝟘 : QStar) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h₂ : (𝟙+𝟙 : QStar) ≤ r249P k := by
        have h : TreeN.PathLE TreeN.two (r248Arity k) :=
            TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ k)))
        have h' := TOField.natCast_le (K := QStar) h
        change (𝟙+(𝟙+𝟘) : QStar) ≤ r249P k at h'
        rw [add_zero] at h'
        exact h'
    have h₃ := TOField.mul_lt_mul_of_pos_left hq h₁
    rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hq)] at h₃
    exact TOField.lt_of_le_of_lt (TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt h₀) h₂) h₃

theorem no_closed_square (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (L : H p → H p) :
    ¬ ∀ x, P p (Q p k) (turn p k m (turn p k m x)) = L (P p (Q p k) x) := by
    intro h
    obtain ⟨f,hf⟩ := witness p k
    have hv (x : H p) : B p (visible p k f) (turn p k m (turn p k m x)) =
        B p (visible p k f) (L (P p (Q p k) x)) := by
        rw [← h,← omegaHaarCompletion_reminimize_selfAdjoint,visible_fixed]
    have hz : B p (visible p k f) (turn p k m (turn p k m (Z p))) = 𝟘 := by
        rw [turn_visible,pullback,turn_visible,turn_detail p k m (TreeN.le_of_lt hkm),
          ← star_pair,← star_pair]
        simp only [omegaHaarCompletion_pair_zero_right,mul_zero,neg_zero,add_zero]
    have hx := hv (detail p k m f)
    rw [squared_read p k m (TreeN.le_of_lt hkm),detail_zero p k m (TreeN.le_of_lt hkm),
      ← omegaHaarCompletion_reminimize_zero p (Q p k),← hv (Z p),hz] at hx
    let a : QStar := ((𝟙+𝟙)*(𝟙+𝟙)) * (𝟙 + -((𝟙+𝟙)*gain k m))
    have ht : (𝟘 : QStar) < 𝟙 + 𝟙 := by
        have hg := TOField.add_lt_add_left (𝟙 : QStar) TOField.zero_lt_one
        rw [add_zero] at hg
        exact TOField.lt_trans TOField.zero_lt_one hg
    have hp := TOField.add_lt_add_left (-((𝟙+𝟙)*gain k m)) (twice_lt_one k m hkm)
    rw [neg_add_cancel,add_comm] at hp
    have ha : a ≠ 𝟘 := LocalStar.ne_zero_of_pos (TOField.mul_pos (TOField.mul_pos ht ht) hp)
    apply detail_nonzero p k m hkm f hf
    have hc := congrArg (fun y => ofQ (inv a) * y) hx
    change ofQ (inv a) * (ofQ a * _) = ofQ (inv a) * 𝟘 at hc
    rw [← mul_assoc,← ofQ_mul,inv_mul_cancel' ha,ofQ_one,one_mul,mul_zero] at hc
    exact hc
end LocalStar.Rootless.StarCompression
