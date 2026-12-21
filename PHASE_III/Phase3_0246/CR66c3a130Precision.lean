import Phase3_0246.CR66c3a130DynamicsCore
import Phase3_0246.CR66c3a130HistoryDynamics
import Phase3_0212.SiblingDarkGram

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ResponseDynamics.Precision
open Energy SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "J" k => Child (r248Arity k)
local notation "W" k => R248Word k
local notation "All" k => Child.enum (r248Arity k)

variable (b : TreeN)

def a := inv (r249P b)

def norm := r249P b * inv (r249M b)

def tail : (W b) → (W b) → QStar
    | [], w => pt w ([] : W b)
    | _i :: v, w => pt w (_i :: v) + a b * tail v w

def gram (v w : W b) := tail b v w + tail b w v + -pt w v

def defect (f : (W b) → QStar) (v : W b) :=
    f v + -(a b * sumL (All b) (fun i => f (i::v)))

def precision (f : (W b) → QStar) : (W b) → QStar
    | [] => norm b * defect b f []
    | i :: v => norm b * (defect b f (i::v) + -(a b * defect b f v))

theorem a_cancel : a b * r249P b = 𝟙 :=
    inv_mul_cancel' (omegaNoteArity_ne_zero (TreeN.succ b))

theorem norm_a : norm b * a b = inv (r249M b) := by
    unfold norm
    rw [mul_right_comm,mul_comm (r249P b),a_cancel,one_mul]

theorem norm_cancel : norm b * (𝟙 + -a b) = 𝟙 := by
    rw [left_distrib,mul_one,mul_neg,norm_a]
    unfold norm
    rw [show -inv (r249M b) = -𝟙 * inv (r249M b) by rw [neg_mul,one_mul],← right_distrib,r249_p_minus_one,
        mul_inv_cancel' (natCast_succ_ne_zero (K := QStar) b)]

theorem tail_off (v w : W b) (h : ¬ ∃ t : W b, v = appL t w) : tail b v w = 𝟘 := by
    induction v with
    | nil =>
        exact pt_ne (fun he => h ⟨[],he⟩)
    | cons i v ih =>
        rw [tail, pt_ne (show i::v ≠ w from fun he => h ⟨[],he⟩), ih, mul_zero, add_zero]
        rintro ⟨t,ht⟩
        exact h ⟨i::t,congrArg (List.cons i) ht⟩

theorem tail_strict (v t : W b) (i : J b) :
    tail b v (appL (i::t) v) = 𝟘 := by
    apply tail_off
    rintro ⟨s,hs⟩
    rw [← appL_assoc] at hs
    have h := WordAlg.appL_eq_self hs.symm
    cases appL_eq_nil h

theorem tail_self (v : W b) : tail b v v = 𝟙 := by
    cases v with
    | nil => exact pt_self _
    | cons i v =>
        rw [tail,pt_self,show tail b v (i::v) = 𝟘 from tail_strict b v [] i,
            mul_zero,add_zero]

theorem tail_desc (v t : W b) :
    tail b (appL t v) v = omegaNoteDecay (TreeN.succ b) (Word.depth t) := by
    induction t with
    | nil => exact tail_self b v
    | cons i t ih =>
        have hn : i :: appL t v ≠ v := fun h => by
            have he := WordAlg.appL_eq_self (m := i::t) h
            cases he
        rw [WordAlg.cons_appL,tail,pt_ne hn,zero_add,ih]
        rfl

theorem gram_symm (v w : W b) : gram b v w = gram b w v := by
    unfold gram
    rw [add_comm (tail b v w),pt_comm w v]

theorem gram_desc (v t : W b) :
    gram b v (appL t v) = omegaNoteDecay (TreeN.succ b) (Word.depth t) := by
    unfold gram
    rw [tail_desc]
    cases t with
    | nil =>
        rw [WordAlg.nil_appL,tail_self,pt_self,add_comm 𝟙,CRing.add_sub_cancel_right]
    | cons i t =>
        rw [tail_strict,pt_ne (fun h => by cases WordAlg.appL_eq_self h.symm),
            zero_add,neg_zero,add_zero]

theorem sum_delta (v w : W b) (j : J b) :
    sumL (All b) (fun i => pt (j::w) (i::v)) = pt w v := by
    calc
        _ = sumL (All b) (fun i => pt j i * pt w v) := by
            apply sumL_congr
            intro i _
            by_cases h : i = j
            · subst i
              rw [pt_self,one_mul]
              by_cases e : v = w
              · subst v
                rw [pt_self,pt_self]
              · rw [pt_ne (fun he => e (List.cons.inj he).2),pt_ne e]
            · rw [pt_ne (fun he => h (List.cons.inj he).1),pt_ne h,zero_mul]
        _ = _ := sumL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j) (fun _ => pt w v)

theorem tail_split (v w : W b) :
    tail b w v = pt w v + a b * sumL (All b) (fun i => tail b w (i::v)) := by
    induction w with
    | nil =>
        have hh : sumL (All b) (fun i => tail b [] (i::v)) = 𝟘 := by
            apply sumL_eq_zero
            intro i _
            rw [tail,pt_ne (fun he => by cases he)]
        rw [tail,pt_comm v [],hh,
            mul_zero,add_zero]
    | cons j w ih =>
        conv => lhs; rw [tail,pt_comm v (j::w),ih]
        have he : (fun i : J b => tail b (j::w) (i::v)) =
            (fun i => pt (j::w) (i::v) + a b * tail b w (i::v)) := by
            funext i
            rw [tail,pt_comm (i::v)]
        rw [he,sumL_add,sum_delta,sumL_mul_left]

theorem gram_child (v w : W b) (i : J b) :
    gram b (i::v) w = a b * tail b v w + tail b w (i::v) := by
    unfold gram
    rw [tail,add_comm (pt w (i::v)),add_right_comm _ (tail b w _),CRing.add_sub_cancel_right]

theorem gram_defect (v w : W b) :
    defect b (fun x => gram b x w) v = (𝟙 + -a b) * tail b v w := by
    have hc : sumL (All b) (fun _ => a b * tail b v w) = tail b v w := by
        rw [sumL_eq_sumList,← FinSum.sumC_eq_fold,sumC_const]
        change r249P b * (a b * tail b v w) = _
        rw [← mul_assoc,mul_comm (r249P b),a_cancel,one_mul]
    unfold defect
    simp only [gram_child,sumL_add,hc]
    unfold gram
    rw [tail_split b v w,add_comm (pt w v),← add_assoc,CRing.add_sub_cancel_right,
        left_distrib,neg_add,add_add_add_comm,add_neg_cancel,add_zero,right_distrib,
        one_mul,neg_mul]

theorem left_inverse (v w : W b) : precision b (fun x => gram b x w) v = pt w v := by
    cases v with
    | nil =>
        rw [precision,gram_defect,← mul_assoc,norm_cancel,one_mul,tail]
    | cons i v =>
        rw [precision,gram_defect,gram_defect,tail,left_distrib (𝟙 + -a b),mul_left_comm (𝟙 + -a b),
            CRing.add_sub_cancel_right,← mul_assoc,norm_cancel,one_mul]

theorem right_inverse (v w : W b) : precision b (gram b v) w = pt w v := by
    rw [show gram b v = (fun x => gram b x v) from funext (gram_symm b v),left_inverse,pt_comm]

theorem defect_root (v : W b) : defect b (pt ([] : W b)) v = pt ([] : W b) v := by
    have he : sumL (All b) (fun i => pt ([] : W b) (i::v)) = 𝟘 := by
        apply sumL_eq_zero
        intro i _
        exact pt_ne (fun h => by cases h)
    rw [defect,he,mul_zero,neg_zero,add_zero]

theorem defect_child (v w : W b) (j : J b) :
    defect b (pt (j::w)) v = pt (j::w) v + -(a b * pt w v) := by
    rw [defect,sum_delta]

theorem root_diagonal : precision b (pt ([] : W b)) [] = norm b := by
    rw [precision,defect_root,pt_self,mul_one]

theorem root_row (w : W b) (j : J b) :
    precision b (pt (j::w)) [] = -(inv (r249M b) * pt w []) := by
    rw [precision,defect_child,pt_ne (fun h => by cases h),zero_add,mul_neg,
        ← mul_assoc,norm_a]

theorem root_column (v : W b) (i : J b) :
    precision b (pt ([] : W b)) (i::v) = -(inv (r249M b) * pt [] v) := by
    rw [precision,defect_root,defect_root,pt_ne (fun h => by cases h),
        zero_add,mul_neg,← mul_assoc,norm_a]

theorem inner_row (v w : W b) (i j : J b) :
    precision b (pt (j::w)) (i::v) =
        norm b * pt (j::w) (i::v) + -(inv (r249M b) * pt w (i::v)) +
        (-(inv (r249M b) * pt (j::w) v) + (inv (r249M b) * a b) * pt w v) := by
    rw [precision,defect_child,defect_child,left_distrib (norm b),left_distrib (norm b),
        mul_neg,← mul_assoc,norm_a,mul_neg,← mul_assoc,norm_a,left_distrib,mul_neg,
        neg_add,neg_neg,mul_assoc]

theorem sibling_row (v : W b) (i j : J b) :
    precision b (pt (j::v)) (i::v) = norm b * pt j i + inv (r249M b) * a b := by
    have h : pt (j::v) (i::v) = pt j i := by
        by_cases e : i = j
        · subst i
          rw [pt_self,pt_self]
        · rw [pt_ne (fun he => e (List.cons.inj he).1),pt_ne e]
    rw [inner_row,h,pt_ne (show i::v ≠ v from WordAlg.gen_ne_self i v),
        pt_ne (show v ≠ j::v from (WordAlg.gen_ne_self j v).symm),pt_self,
        mul_zero,neg_zero,add_zero,zero_add,mul_one]

theorem sibling_coupling (v : W b) (i j : J b) (h : i ≠ j) :
    gram b (i::v) (j::v) = 𝟘 ∧
    precision b (pt (j::v)) (i::v) = inv (r249M b) * a b ∧
    𝟘 < precision b (pt (j::v)) (i::v) := by
    rw [gram_child,show tail b v (j::v) = 𝟘 from tail_strict b v [] j,tail,
        pt_ne (show j::v ≠ i::v from fun e => h (List.cons.inj e).1.symm),
        show tail b v (i::v) = 𝟘 from tail_strict b v [] i,mul_zero,zero_add,zero_add,
        sibling_row,pt_ne h,mul_zero,zero_add]
    exact ⟨rfl,rfl,mul_pos (inv_pos (natCast_pos (TreeN.zero_lt_succ _)))
        (inv_pos (natCast_pos (TreeN.zero_lt_succ _)))⟩

theorem parent_entry (v : W b) (i : J b) :
    precision b (pt v) (i::v) = -inv (r249M b) := by
    cases v with
    | nil => rw [root_column,pt_self,mul_one]
    | cons j w =>
        have he : i::j::w ≠ w := fun h => by
            have hz := WordAlg.appL_eq_self (m := [i,j]) h
            cases hz
        rw [inner_row,pt_ne (show i::j::w ≠ j::w from WordAlg.gen_ne_self i _),pt_ne he,
            pt_self,pt_ne (show j::w ≠ w from WordAlg.gen_ne_self j _),mul_zero,mul_zero,
            mul_one,mul_zero,neg_zero,add_zero,zero_add,add_zero]

theorem gram_incomparable (v w : W b) (h : ¬ ∃ t : W b, v = appL t w)
    (k : ¬ ∃ t : W b, w = appL t v) : gram b v w = 𝟘 := by
    rw [gram,tail_off b v w h,tail_off b w v k,
        pt_ne (show v ≠ w from fun e => h ⟨[],e⟩),neg_zero,add_zero,add_zero]

theorem tail_rebase (v w : W b) (c : J b) :
    tail b (appL v [c]) (appL w [c]) = tail b v w := by
    induction v with
    | nil =>
        cases w with
        | nil => rw [tail_self,tail_self]
        | cons j w =>
            rw [WordAlg.nil_appL,WordAlg.cons_appL,
                show tail b [c] (j::appL w [c]) = 𝟘 from tail_strict b [c] w j,
                tail,pt_ne (fun he => by cases he)]
    | cons i v ih =>
        have he : pt (appL w [c]) (appL (i::v) [c]) = pt w (i::v) := by
            by_cases h : i::v = w
            · subst w
              rw [pt_self,pt_self]
            · rw [pt_ne (fun e => h (WordAlg.appL_right_cancel e)),pt_ne h]
        rw [WordAlg.cons_appL] at he ⊢
        rw [tail,he,ih,tail]

theorem gram_rebase (v w : W b) (c : J b) :
    gram b (appL v [c]) (appL w [c]) = gram b v w := by
    unfold gram
    rw [tail_rebase,tail_rebase]
    by_cases h : v = w
    · subst v
      rw [pt_self,pt_self]
    · rw [pt_ne (fun e => h (WordAlg.appL_right_cancel e)),pt_ne h]

variable (o : N) (d : TreeN) (hd : TreeN.PathLE b d)

theorem profile_disjoint (v w : W b)
    (h : ∀ z, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o v) z →
        ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o w) z) :
    B o (r249Profile o b d hd v) (r249Profile o b d hd w) = 𝟘 ∧ gram b v w = 𝟘 := by
    have hh : R251EdgeDisjoint (r249Deep o b d v) (r249Deep o b d w) := by
        apply r251_disjoint_of_no_reach
        · intro e
          obtain ⟨t,ht⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp e
          exact h _ ⟨ArityEmbedding.wordOmega t,ht⟩ ⟨[],rfl⟩
        · intro e
          obtain ⟨t,ht⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp e
          exact h _ ⟨[],rfl⟩ ⟨ArityEmbedding.wordOmega t,ht⟩
    constructor
    · rw [← r249_profile_fixed o b d hd v,omegaHaarCompletion_reminimize_selfAdjoint,
            ← r249_profile_fixed o b d hd w,omegaHaarCompletion_reminimize_disjoint_zero o _ _ _ hh,
            omegaHaarCompletion_pair_zero_right]
    · apply gram_incomparable
      · intro he
        exact h _ ⟨[],rfl⟩ ((omegaSelectedCone_iff_suffix TreeN.zero o w v).mpr he)
      · intro he
        exact h _ ((omegaSelectedCone_iff_suffix TreeN.zero o v w).mpr he) ⟨[],rfl⟩

theorem profile_nonempty (v w : W b) (hv : v ≠ []) (hw : w ≠ []) :
    B o (r249Profile o b d hd v) (r249Profile o b d hd w) =
        ofQ (gram b v w) * ofQ (r248CEnergy b d) := by
    rcases r249_trichotomy o b v w with ⟨t,ht⟩ | ⟨t,i,ht⟩ | h
    · subst w
      rw [gram_desc]
      cases v with
      | nil => exact False.elim (hv rfl)
      | cons j v => exact p3df_profile_pair_descendant o b d hd v t j
    · subst v
      rw [omegaHaarCompletion_pair_comm,gram_symm,gram_desc]
      cases w with
      | nil => exact False.elim (hw rfl)
      | cons j w => exact p3df_profile_pair_descendant o b d hd w _ j
    · obtain ⟨hp,hg⟩ := profile_disjoint b o d hd v w h
      rw [hp,hg,ofQ_zero,zero_mul]

def profile (c : J b) (v : W b) : H o := r249Profile o b d hd (appL v [c])

theorem profile_gram (c : J b) (v w : W b) :
    B o (profile b o d hd c v) (profile b o d hd c w) =
        ofQ (gram b v w) * ofQ (r248CEnergy b d) := by
    unfold profile
    rw [profile_nonempty b o d hd _ _ (fun h => by cases appL_eq_nil h)
        (fun h => by cases appL_eq_nil h),gram_rebase]

def vectorDefect (f : (W b) → H o) (v : W b) : H o :=
    D o (f v) (S o (ofQ (a b)) (p3bFiniteLinearSum o (All b) (fun i => f (i::v)) (fun _ => 𝟙)))

def dual (f : (W b) → H o) : (W b) → H o
    | [] => S o (ofQ (norm b)) (vectorDefect b o f [])
    | i::v => S o (ofQ (norm b)) (D o (vectorDefect b o f (i::v))
        (S o (ofQ (a b)) (vectorDefect b o f v)))

theorem vector_defect_pair (f : (W b) → H o) (y : H o) (r : TreeR QStar)
    (g : (W b) → QStar) (h : ∀ v, B o y (f v) = r * ofQ (g v)) (v : W b) :
    B o y (vectorDefect b o f v) = r * ofQ (defect b g v) := by
    rw [vectorDefect,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        p3b_finite_linear_sum_pair]
    simp only [one_mul,h]
    rw [sumRL_mul_left,sumRL_ofQ (fun i : J b => g (i::v)),mul_left_comm (ofQ (a b)),
        defect,ofQ_add,ofQ_neg,ofQ_mul,left_distrib,mul_neg]

theorem dual_pair (f : (W b) → H o) (y : H o) (r : TreeR QStar)
    (g : (W b) → QStar) (h : ∀ v, B o y (f v) = r * ofQ (g v)) (v : W b) :
    B o y (dual b o f v) = r * ofQ (precision b g v) := by
    cases v with
    | nil =>
        rw [dual,omegaHaarCompletion_pair_scale_right,vector_defect_pair b o f y r g h,
            precision,ofQ_mul,mul_left_comm]
    | cons i v =>
        rw [dual,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_scale_right,vector_defect_pair b o f y r g h,
            vector_defect_pair b o f y r g h,mul_left_comm (ofQ (a b)),← mul_neg,
            ← left_distrib,mul_left_comm (ofQ (norm b)),precision,ofQ_mul,ofQ_add,ofQ_neg,ofQ_mul]

theorem native_dual (c : J b) (v w : W b) :
    B o (profile b o d hd c w) (dual b o (profile b o d hd c) v) =
        ofQ (r248CEnergy b d) * ofQ (pt v w) := by
    rw [dual_pair b o _ _ (ofQ (r248CEnergy b d)) (gram b w) (fun u => by
        rw [profile_gram,mul_comm]),right_inverse]

theorem stiffness_test (c : J b) (K : R165Endo o) (hk : OmegaHaarSkewOperator o K)
    (v : W b) (he : stiffness o K (profile b o d hd c v) = dual b o (profile b o d hd c) v)
    (w : W b) :
    B o (K (profile b o d hd c v)) (K (profile b o d hd c w)) =
        ofQ (r248CEnergy b d) * ofQ (pt v w) := by
    rw [← stiffness_pair o K hk,he,omegaHaarCompletion_pair_comm,native_dual]

theorem profile_energy_ne (hlt : TreeN.PathLT b d) : ofQ (r248CEnergy b d) ≠ 𝟘 := by
    intro e
    rw [← ofQ_zero] at e
    exact ne_of_lt (r249C_energy_pos b d hlt) (ofQ_injective e.symm)

theorem silent_obstruction (hlt : TreeN.PathLT b d) (c : J b) (K : R165Endo o)
    (hk : OmegaHaarSkewOperator o K) (v : W b) (hz : K (profile b o d hd c v) = Z o) :
    stiffness o K (profile b o d hd c v) ≠ dual b o (profile b o d hd c) v := by
    intro he
    have e := stiffness_test b o d hd c K hk v he v
    rw [hz,omegaHaarCompletion_pair_zero_left,pt_self,ofQ_one,mul_one] at e
    exact profile_energy_ne b d hlt e.symm

theorem repeated_obstruction (hlt : TreeN.PathLT b d) (c : J b) (K : R165Endo o)
    (hk : OmegaHaarSkewOperator o K) (v w : W b) (hn : w ≠ v)
    (hz : K (profile b o d hd c v) = K (profile b o d hd c w)) :
    stiffness o K (profile b o d hd c v) ≠ dual b o (profile b o d hd c) v := by
    intro he
    have h1 := stiffness_test b o d hd c K hk v he v
    have h2 := stiffness_test b o d hd c K hk v he w
    rw [pt_self,ofQ_one,mul_one] at h1
    rw [← hz,h1,pt_ne hn,ofQ_zero,mul_zero] at h2
    exact profile_energy_ne b d hlt h2

theorem native_precision (c : J b) (v w : W b) :
    B o (dual b o (profile b o d hd c) w) (dual b o (profile b o d hd c) v) =
        ofQ (r248CEnergy b d) * ofQ (precision b (pt w) v) := by
    apply dual_pair
    intro x
    rw [omegaHaarCompletion_pair_comm,native_dual]

theorem precision_symm (v w : W b) : precision b (pt w) v = precision b (pt v) w := by
    let o : N := OmegaNode.spine TreeZ.zeroZ
    let d' := TreeN.succ b
    let c : J b := Child.first (TreeN.zero_lt_succ _)
    have hl := TreeN.lt_succ_self b
    have hh := TreeN.le_of_lt hl
    have hp := native_precision b o d' hh c v w
    rw [omegaHaarCompletion_pair_comm,native_precision] at hp
    apply ofQ_injective
    exact TreeR.mul_left_cancel_of_ne (profile_energy_ne b d' hl) hp.symm

theorem dual_coefficient (c : J b) (L : List (W b)) (hn : NodupL L)
    (u : (W b) → TreeR QStar) (v : W b) (hv : InL v L) :
    B o (profile b o d hd c v) (p3bFiniteLinearSum o L (dual b o (profile b o d hd c)) u) =
        ofQ (r248CEnergy b d) * u v := by
    rw [p3b_finite_linear_sum_pair]
    calc
        _ = sumRL L (fun w => ofQ (pt v w) * (ofQ (r248CEnergy b d) * u w)) := by
            apply sumRL_congr
            intro w _
            rw [native_dual,pt_comm w v,mul_comm (u w),mul_assoc,mul_left_comm]
        _ = _ := sumRL_pt_mem hn hv (fun w => ofQ (r248CEnergy b d) * u w)

theorem finite_definite (hlt : TreeN.PathLT b d) (c : J b) (L : List (W b))
    (hn : NodupL L) (u : (W b) → TreeR QStar) (v : W b) (hv : InL v L) (hu : u v ≠ 𝟘) :
    let x := p3bFiniteLinearSum o L (dual b o (profile b o d hd c)) u
    𝟘 ≤ B o x x ∧ B o x x ≠ 𝟘 := by
    intro x
    refine ⟨omegaHaarCompletion_pair_nonneg o x,?_⟩
    intro eq
    have hz := (omegaHaarCompletion_pair_definite o x).mp eq
    have hc := dual_coefficient b o d hd c L hn u v hv
    change B o _ x = _ at hc
    rw [hz,omegaHaarCompletion_pair_zero_right] at hc
    exact hu (r246C_real_cancel _ (ne_of_lt (r249C_energy_pos b d hlt)).symm _ hc.symm)

theorem no_modal_column (hlt : TreeN.PathLT b d) (c : J b) (v : W b) (s : TreeR QStar) :
    dual b o (profile b o d hd c) v ≠ S o s (profile b o d hd c v) := by
    intro he
    have hh := native_dual b o d hd c v v
    rw [he,omegaHaarCompletion_pair_scale_right,profile_gram,
        show gram b v v = 𝟙 from gram_desc b v [],ofQ_one,one_mul,
        pt_self,ofQ_one,mul_one] at hh
    have hs : s = 𝟙 := by
        apply TreeR.mul_left_cancel_of_ne (profile_energy_ne b d hlt)
        rw [mul_one,mul_comm]
        exact hh
    have ht := native_dual b o d hd c v (c::v)
    rw [he,hs,omegaHaarCompletion_scale_one,profile_gram,gram_symm,
        show gram b v (c::v) = a b from by
          have hg := gram_desc b v [c]
          change gram b v (c::v) = a b * 𝟙 at hg
          rw [hg,mul_one],
        pt_ne (show c::v ≠ v from WordAlg.gen_ne_self c v),ofQ_zero,mul_zero] at ht
    exact profile_energy_ne b d hlt
        (r246C_real_cancel _ (inv_ne_zero (omegaNoteArity_ne_zero (TreeN.succ b))) _ ht)

theorem equal_width_degenerate (c : J b) (v : W b) :
    profile b o b (TreeN.le_refl _) c v = Z o := by
    apply (omegaHaarCompletion_pair_definite o _).mp
    rw [profile_gram,r248C_energy_diag,ofQ_zero,mul_zero]




theorem span_obstruction (hlt : TreeN.PathLT b d) (c : J b) (L : List (W b))
    (hn : NodupL L) (u : (W b) → TreeR QStar) (v : W b) (hv : InL v L) (hu : u v ≠ 𝟘)
    (K : R165Endo o) (hk : OmegaHaarSkewOperator o K)
    (hz : K (p3bFiniteLinearSum o L (profile b o d hd c) u) = Z o) :
    stiffness o K (profile b o d hd c v) ≠ dual b o (profile b o d hd c) v := by
    intro he
    have hc : B o (dual b o (profile b o d hd c) v)
        (p3bFiniteLinearSum o L (profile b o d hd c) u) =
            ofQ (r248CEnergy b d) * u v := by
        rw [← dual_coefficient b o d hd c L hn u v hv,p3b_finite_linear_sum_pair,
            p3b_finite_linear_sum_pair]
        apply sumRL_congr
        intro w _
        rw [omegaHaarCompletion_pair_comm _ (dual _ _ _ _),native_dual,native_dual,pt_comm]
    rw [← he,stiffness_pair o K hk,hz,omegaHaarCompletion_pair_zero_right] at hc
    exact hu (r246C_real_cancel _ (ne_of_lt (r249C_energy_pos b d hlt)).symm _ hc.symm)

theorem history_obstruction (hlt : TreeN.PathLT b d) (c : J b) (L : List (W b))
    (hn : NodupL L) (u : (W b) → TreeR QStar) (v : W b) (hv : InL v L) (hu : u v ≠ 𝟘)
    (ws : List (List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex)))
    (hf : ∀ w, InL w ws → r181ResponseEval o (r186HistoryExpr w)
        (p3bFiniteLinearSum o L (profile b o d hd c) u) =
        p3bFiniteLinearSum o L (profile b o d hd c) u) :
    stiffness o (generator o ws) (profile b o d hd c v) ≠ dual b o (profile b o d hd c) v :=
    span_obstruction b o d hd hlt c L hn u v hv hu _ (generator_skew o ws)
        (aggregate_fixed o ws _ hf)

theorem calibrated_energy (c : J b) (v : W b) (K : R165Endo o)
    (hk : OmegaHaarSkewOperator o K)
    (he : stiffness o K (profile b o d hd c v) = dual b o (profile b o d hd c) v) :
    let x := profile b o d hd c v
    hamiltonian o K x (K x) = omegaHaarCompletion_energy o x ∧ lagrangian o K x (K x) = 𝟘 := by
    intro x
    have hh := stiffness_test b o d hd c K hk v he v
    rw [pt_self,ofQ_one,mul_one] at hh
    refine ⟨(energy_graph o K x).1.trans ?_,(energy_graph o K x).2⟩
    unfold x
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,hh,
        profile_gram,show gram b v v = 𝟙 from gram_desc b v [],ofQ_one,one_mul]

end LocalStar.Rootless.ResponseDynamics.Precision
