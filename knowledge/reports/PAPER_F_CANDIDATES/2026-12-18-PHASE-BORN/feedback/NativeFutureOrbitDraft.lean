import SwitchBlockDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperFFutureOrbit

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "I" => OmegaHaarAnchorIndex
local notation "W" => p3psWord
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "V" => ffMCSibV
local notation "K" => ffMCSibCut
local notation "J" => fun k => Child (r248Arity k)

def Allowed (L w : List I) : Prop := ∀ a ∈ w, a ∈ L

def Reach (p : N) (L : List I) (x y : H p) : Prop :=
    ∃ w, Allowed L w ∧ W p w x = y

def Always (p : N) (L : List I) (test : H p → Prop) (x : H p) : Prop :=
    ∀ w, Allowed L w → test (W p w x)

theorem word_combine (p : N) (u v : List I) (x : H p) :
    W p (u ++ v) x = W p v (W p u x) := List.foldl_append

theorem word_undo (p : N) (w : List I) (x : H p) :
    W p w.reverse (W p w x) = x := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
        rw [List.reverse_cons,word_combine]
        change R p a (W p w.reverse (W p w (R p a x))) = x
        rw [ih,omegaHaarCompletion_reflection_involution]

theorem allowed_reverse (L w : List I) (hw : Allowed L w) : Allowed L w.reverse :=
    fun a ha => hw a (List.mem_reverse.mp ha)

theorem allowed_append (L w u : List I) (hw : Allowed L w) (hu : Allowed L u) : Allowed L (w ++ u) :=
    fun a ha => (List.mem_append.mp ha).elim (hw a) (hu a)

theorem recover_word (p : N) (L w u : List I) (hw : Allowed L w) (hu : Allowed L u) (x : H p) :
    Allowed L (w.reverse ++ u) ∧ W p (w.reverse ++ u) (W p w x) = W p u x := by
    refine ⟨allowed_append L _ _ (allowed_reverse L w hw) hu,?_⟩
    rw [word_combine,word_undo]

theorem future_orbit (p : N) (L w : List I) (hw : Allowed L w) (x y : H p) :
    Reach p L (W p w x) y ↔ Reach p L x y := by
    constructor
    · rintro ⟨u,hu,hy⟩
      exact ⟨w ++ u,allowed_append L w u hw hu,(word_combine p w u x).trans hy⟩
    · rintro ⟨u,hu,hy⟩
      have hh := recover_word p L w u hw hu x
      exact ⟨w.reverse ++ u,hh.1,hh.2.trans hy⟩

theorem permanent_iff (p : N) (L w : List I) (hw : Allowed L w) (test : H p → Prop) (x : H p) :
    Always p L test (W p w x) ↔ Always p L test x := by
    constructor
    · intro h u hu
      have hh := recover_word p L w u hw hu x
      rw [← hh.2]
      exact h _ hh.1
    · intro h u hu
      rw [← word_combine]
      exact h _ (allowed_append L w u hw hu)

theorem adaptive_orbit (p : N) (L : List I) (history : H p → List I)
    (hh : ∀ x, Allowed L (history x)) (x y : H p) :
    Reach p L (W p (history x) x) y ↔ Reach p L x y :=
    future_orbit p L _ (hh x) x y

theorem permanent_dark (p : N) (L w : List I) (hw : Allowed L w)
    (test : H p → F) (x : H p) :
    (∀ u, Allowed L u → test (W p u (W p w x)) = 𝟘) ↔
    (∀ u, Allowed L u → test (W p u x) = 𝟘) :=
    permanent_iff p L w hw (fun y => test y = 𝟘) x

theorem block_iff (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (w : List I)
    (hw : Allowed (ffSwitchAlphabet p k i j) w) (x : H p) :
    CL21Span p (ffSwitchBlockBasis p k i j) (W p w x) ↔
    CL21Span p (ffSwitchBlockBasis p k i j) x := by
    constructor
    · intro hx
      have hh := ff_switch_block_words_closed p k i j h w.reverse (allowed_reverse _ w hw) hx
      rw [word_undo] at hh
      exact hh
    · exact ff_switch_block_words_closed p k i j h w hw

def BlockEq (p : N) (k : TreeN) (i j : J k) (x y : H p) : Prop :=
    ∀ a ∈ ffSwitchBlockBasis p k i j, B p a x = B p a y

theorem block_read_iff (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (w : List I)
    (hw : Allowed (ffSwitchAlphabet p k i j) w) (x y : H p) :
    BlockEq p k i j (W p w x) (W p w y) ↔ BlockEq p k i j x y := by
    constructor
    · intro hh
      have he := ff_switch_block_reads_no_forcing p k i j h w.reverse
          (allowed_reverse _ w hw) _ _ hh
      rw [word_undo,word_undo] at he
      exact he
    · exact ff_switch_block_reads_no_forcing p k i j h w hw x y

private theorem project_eq (p : N) (a : I) (v x y : H p)
    (h0 : B p v x = B p v y) (ha : B p v (R p a x) = B p v (R p a y)) :
    B p (P p a v) x = B p (P p a v) y := by
    rw [← omegaHaarCompletion_reflection_selfAdjoint,← omegaHaarCompletion_reflection_selfAdjoint] at ha
    unfold omegaHaarCompletion_reflection at ha
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,h0] at ha
    have hh := congrArg (fun z : F => ofQ (eps TreeN.one : QStar)*z) (CRing.add_right_cancel ha)
    rw [← mul_assoc,← mul_assoc,mul_comm (ofQ (eps TreeN.one : QStar)),r165Two_half,one_mul,one_mul] at hh
    exact hh

def FourTests (p : N) (k : TreeN) (i j : J k) (x y : H p) : Prop :=
    let v := D p (V p k i) (V p k j)
    let eq := fun w => B p v (W p w x) = B p v (W p w y)
    eq [] ∧ eq [K p k i] ∧ eq [K p k j] ∧ eq [r249Base p k,K p k i]

theorem recover_block (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (x y : H p)
    (ht : FourTests p k i j x y) : BlockEq p k i j x y := by
    let v := D p (V p k i) (V p k j)
    let q := r249Base p k
    let a := K p k i
    let c := K p k j
    obtain ⟨h0,ha,hc,hqa⟩ := ht
    have hxy : B p v x = B p v y := h0
    have hu := project_eq p a v x y hxy ha
    have ht' := project_eq p c v x y hxy hc
    have hqv : P p q v = v := by
        unfold v q
        rw [omegaHaarCompletion_reminimize_difference,r249_eval_fixed p k [] i,r249_eval_fixed p k [] j]
    have hq : B p v (R p q x) = B p v (R p q y) := by
        unfold omegaHaarCompletion_reflection
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
            ← omegaHaarCompletion_reminimize_selfAdjoint,← omegaHaarCompletion_reminimize_selfAdjoint,hqv,hxy]
    have hqu := project_eq p q (P p a v) x y hu (project_eq p a v _ _ hq hqa)
    have hqav : P p q (P p a v) = omegaHaarCompletion_scale p (ffSwitchContrastLambda k) (V p k i) :=
        (ff_switch_one_cut_cross p k i j h).1
    rw [hqav,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left] at hqu
    have hri : ofQ (r249P k*r249P k)*ffSwitchContrastLambda k = 𝟙 := by
        rw [(ff_switch_native_lambdas k).1,← ofQ_mul]
        rw [mul_mul_mul_comm (r249P k) (r249P k) (inv (r249P k)) (inv (r249P k)),
            mul_inv_cancel' (show r249P k ≠ 𝟘 from omegaNoteArity_ne_zero (TreeN.succ k)),mul_one,ofQ_one]
    have hi := congrArg (fun z : F => ofQ (r249P k*r249P k)*z) hqu
    rw [← mul_assoc,← mul_assoc,hri,one_mul,one_mul] at hi
    unfold v at hxy
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,hi] at hxy
    have hj := congrArg Neg.neg (CRing.add_left_cancel hxy)
    rw [neg_neg,neg_neg] at hj
    intro b hb
    change b ∈ [V p k i,V p k j,P p a v,P p c v] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with he | he | he | he
    · exact he.symm ▸ hi
    · exact he.symm ▸ hj
    · exact he.symm ▸ hu
    · exact he.symm ▸ ht'

local notation "A" => omegaHaarCompletion_add

theorem block_separates (p : N) (k : TreeN) (i j : J k) (x y : H p)
    (hx : CL21Span p (ffSwitchBlockBasis p k i j) x)
    (hy : CL21Span p (ffSwitchBlockBasis p k i j) y)
    (he : BlockEq p k i j x y) : x = y := by
    have test (u : H p) (hu : CL21Span p (ffSwitchBlockBasis p k i j) u) :
        B p u x = B p u y := by
        induction hu with
        | zero => rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_left]
        | generator hm => exact he _ hm
        | add _ _ h₁ h₂ =>
            rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,h₁,h₂]
        | neg _ ih => rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_left,ih]
        | scale r _ ih => rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,ih]
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply (omegaHaarCompletion_pair_definite p _).mp
    have hh := test (D p x y) (.add hx (.neg hy))
    rw [omegaHaarCompletion_pair_difference_right,hh,add_neg_cancel]

theorem four_after_history (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (w : List I)
    (hw : Allowed (ffSwitchAlphabet p k i j) w) (x y : H p)
    (hx : CL21Span p (ffSwitchBlockBasis p k i j) x)
    (hy : CL21Span p (ffSwitchBlockBasis p k i j) y) :
    FourTests p k i j (W p w x) (W p w y) ↔ x = y := by
    constructor
    · intro ht
      exact block_separates p k i j x y hx hy
          ((block_read_iff p k i j h w hw x y).mp (recover_block p k i j h _ _ ht))
    · intro he
      rw [he]
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem four_dark_iff (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) (w : List I)
    (hw : Allowed (ffSwitchAlphabet p k i j) w) (x : H p)
    (hx : CL21Span p (ffSwitchBlockBasis p k i j) x) :
    FourTests p k i j (W p w x) (Z p) ↔ x = Z p := by
    have hh := four_after_history p k i j h w hw x (Z p) hx .zero
    rw [p3ps_word_zero p w] at hh
    exact hh

local notation "S" => omegaHaarCompletion_scale

private theorem dark_step (p : N) (a : I) (v x : H p) (h0 : B p v x = 𝟘)
    (ha : B p v (P p a x) = 𝟘) : B p v (R p a x) = 𝟘 := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        h0,ha,mul_zero,neg_zero,add_zero]

theorem sharp_depth (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (hne : (𝟙 : F) + ofQ (-inv (r249M k)) ≠ 𝟘)
    (hmu : ffSwitchCollectiveLambda k ≠ 𝟙) :
    let v := D p (V p k i) (V p k j)
    ∃ x, CL21Span p (ffSwitchBlockBasis p k i j) x ∧
        B p v x = 𝟘 ∧ (∀ b ∈ ffSwitchAlphabet p k i j, B p v (R p b x) = 𝟘) ∧
        B p v (W p [r249Base p k,K p k i] x) ≠ 𝟘 := by
    let v := D p (V p k i) (V p k j)
    let w := A p (V p k i) (V p k j)
    let q := r249Base p k
    let a := K p k i
    let c := K p k j
    let m := ffSwitchCollectiveLambda k
    let x := D p w (A p (P p a w) (P p c w))
    have hw : CL21Span p (ffSwitchBlockBasis p k i j) w :=
        .add (.generator (.head _)) (.generator (.tail _ (.head _)))
    have hx : CL21Span p (ffSwitchBlockBasis p k i j) x :=
        .add hw (.neg (.add (ff_switch_block_project_closed p k i j h a (.tail _ (.head _)) hw)
            (ff_switch_block_project_closed p k i j h c (.tail _ (.tail _ (.head _))) hw)))
    have ha : P p a x = Z p := by
        unfold x
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add p a (P p a w) (P p c w),
            omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
            (ff_ew_sibling_actual_disjoint p k i j h),omegaHaarCompletion_add_zero]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hc : P p c x = Z p := by
        unfold x
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add p c (P p a w) (P p c w),
            omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
            (ff_ew_sibling_actual_disjoint p k j i h.symm),omegaHaarCompletion_zero_add]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hqv : P p q v = v := by
        unfold v q
        rw [omegaHaarCompletion_reminimize_difference,r249_eval_fixed p k [] i,r249_eval_fixed p k [] j]
    have hqw : P p q w = w := by
        unfold w q
        rw [omegaHaarCompletion_reminimize_add,r249_eval_fixed p k [] i,r249_eval_fixed p k [] j]
    have hqx : P p q x = D p w (S p m w) := by
        have h1 : P p q (P p a w) = S p m (V p k i) := (ff_switch_one_cut_cross p k i j h).2.2.1
        have h2 : P p q (P p c w) = S p m (V p k j) := (ff_switch_one_cut_cross p k i j h).2.2.2
        unfold x
        rw [omegaHaarCompletion_reminimize_difference,hqw,omegaHaarCompletion_reminimize_add,h1,h2]
        unfold w
        rw [omegaHaarCompletion_scale_add]
    have hi : B p (V p k i) (V p k i) = 𝟙 := r249_eval_unit p k [] i
    have hj : B p (V p k j) (V p k j) = 𝟙 := r249_eval_unit p k [] j
    have hvw : B p v w = 𝟘 := by
        unfold v w
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,hi,hj,omegaHaarCompletion_pair_comm p (V p k j) (V p k i),
            add_comm (B p (V p k i) (V p k j)) 𝟙,add_neg_cancel]
    have hvq : B p v (P p q x) = 𝟘 := by
        rw [hqx,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            hvw,mul_zero,neg_zero,add_zero]
    have h0 := hvq
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,hqv] at h0
    have hh (b : I) (hb : b ∈ ffSwitchAlphabet p k i j) : B p v (R p b x) = 𝟘 := by
        apply dark_step p b v x h0
        change b ∈ [q,a,c] at hb
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with he | he | he
        · rw [he,hvq]
        · rw [he,ha,omegaHaarCompletion_pair_zero_right]
        · rw [he,hc,omegaHaarCompletion_pair_zero_right]
    refine ⟨x,hx,h0,hh,?_⟩
    intro hqa
    have hz (u : List I) : B p v (W p u (Z p)) = 𝟘 := by
        rw [p3ps_word_zero,omegaHaarCompletion_pair_zero_right]
    have hf : FourTests p k i j x (Z p) := ⟨h0.trans (hz []).symm,
        (hh a (.tail _ (.head _))).trans (hz [a]).symm,
        (hh c (.tail _ (.tail _ (.head _)))).trans (hz [c]).symm,
        hqa.trans (hz [q,a]).symm⟩
    have hxz := block_separates p k i j x (Z p) hx .zero (recover_block p k i j h _ _ hf)
    have ht : B p (V p k i) (P p q x) = 𝟘 := by
        rw [hxz,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_pair_zero_right]
    rw [hqx,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right] at ht
    unfold w at ht
    rw [omegaHaarCompletion_pair_add_right,hi,ff_ew_sibling_visible_gram p k i j h] at ht
    let d := (𝟙 : F) + ofQ (-inv (r249M k))
    have ht' : d*(𝟙 + -m) = 𝟘 := by
        rw [left_distrib,mul_one,mul_neg,mul_comm d m]
        exact ht
    exact hmu ((LocalStar.sub_eq_zero_iff _ _).mp (TreeR.eq_zero_of_mul_eq_zero_of_ne hne ht')).symm

theorem sharp_ternary (p : N) (i j : J TreeN.one) (h : i ≠ j) :
    let k := TreeN.one
    let v := D p (V p k i) (V p k j)
    ∃ x, CL21Span p (ffSwitchBlockBasis p k i j) x ∧
        B p v x = 𝟘 ∧ (∀ b ∈ ffSwitchAlphabet p k i j, B p v (R p b x) = 𝟘) ∧
        B p v (W p [r249Base p k,K p k i] x) ≠ 𝟘 := by
    apply sharp_depth p TreeN.one i j h
    · intro he
      rw [← ofQ_one,← ofQ_add,← ofQ_zero] at he
      have hne : (𝟙 : QStar) + -inv (r249M TreeN.one) ≠ 𝟘 :=
          of_decide_eq_false (inst := decEqK _ _) rfl
      exact hne (ofQ_injective he)
    · intro he
      rw [(ff_switch_native_lambdas TreeN.one).2,← ofQ_one] at he
      let a := inv (r249P TreeN.one)
      have hne : ((a*a)*(a*(r249P TreeN.one + -(𝟙+𝟙)))) ≠ (𝟙:QStar) :=
          of_decide_eq_false (inst := decEqK _ _) rfl
      exact hne (ofQ_injective he)

end CNNA.PaperFFutureOrbit
