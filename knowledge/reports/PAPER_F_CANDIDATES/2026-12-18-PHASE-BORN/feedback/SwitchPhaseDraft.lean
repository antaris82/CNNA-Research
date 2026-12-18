import Phase3_0212.SiblingDarkGram

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "V" => ffMCSibV
local notation "K" => ffMCSibCut
local notation "J" => fun k => Child (r248Arity k)

theorem ff_switch_disjoint_sum_difference (p : N) (a c : OmegaHaarAnchorIndex)
    (h : R251EdgeDisjoint a c) (v : H p) :
    R p a (A p (P p a v) (P p c v)) = D p (P p a v) (P p c v) := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ h,omegaHaarCompletion_add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
        omegaRealTwo_mul_eq_add,neg_add,← add_assoc,add_assoc (B p w (P p a v)),
        add_neg_cancel,add_zero]

private theorem switch_equal_on_cut (p : N) (a q : OmegaHaarAnchorIndex) (u v : H p)
    (hu : P p q u = u) (hv : P p q v = v)
    (h : P p q (P p a u) = P p q (P p a v)) : P p a u = P p a v := by
    let x := D p u v
    have hx : P p q x = x := by
        change P p q (D p u v) = D p u v
        rw [omegaHaarCompletion_reminimize_difference,hu,hv]
    have hz : P p q (P p a x) = Z p := by
        change P p q (P p a (D p u v)) = Z p
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,h]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hzero : P p a x = Z p := by
        apply (omegaHaarCompletion_pair_definite p _).mp
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
        rw [omegaHaarCompletion_pair_comm p (P p a x) x]
        calc
            B p x (P p a x) = B p (P p q x) (P p a x) := congrArg (fun y => B p y (P p a x)) hx.symm
            _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]
    change P p a (D p u v) = Z p at hzero
    rw [omegaHaarCompletion_reminimize_difference] at hzero
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp hzero

def ffSwitchContrastLambda (k : TreeN) : F :=
    ofQ (ffGapAdjacent k + -ffEWSiblingCrossQ k)

def ffSwitchCollectiveLambda (k : TreeN) : F :=
    ofQ (ffGapAdjacent k + ffEWSiblingCrossQ k)

private theorem switch_pair_scale_sum (p : N) (a b : F) (x : H p) :
    A p (S p a x) (S p b x) = S p (a+b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib]

private theorem switch_pair_scale_sub (p : N) (a b : F) (x : H p) :
    D p (S p a x) (S p b x) = S p (a+-b) x := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem ff_switch_one_cut_cross (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let v := D p (V p k i) (V p k j)
    let w := A p (V p k i) (V p k j)
    let a := K p k i
    let c := K p k j
    let l := ffSwitchContrastLambda k
    let m := ffSwitchCollectiveLambda k
    P p (r249Base p k) (P p a v) = S p l (V p k i) ∧
    P p (r249Base p k) (P p c v) = S p (-l) (V p k j) ∧
    P p (r249Base p k) (P p a w) = S p m (V p k i) ∧
    P p (r249Base p k) (P p c w) = S p m (V p k j) := by
    dsimp only
    have hself (i : J k) :
        P p (r249Base p k) (P p (K p k i) (V p k i)) = S p (ofQ (ffGapAdjacent k)) (V p k i) := by
        rw [ff_mc_sibling_compressed,r249_amp_selected,mul_one]
    have hcross (i j : J k) (h : i ≠ j) :
        P p (r249Base p k) (P p (K p k i) (V p k j)) = S p (ofQ (ffEWSiblingCrossQ k)) (V p k i) := by
        rw [ff_mc_sibling_compressed,r249_amp_other k j i h,ff_ew_sibling_cross_coefficient]
    refine ⟨?_,?_,?_,?_⟩
    · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
          hself,hcross i j h,switch_pair_scale_sub,ffSwitchContrastLambda,ofQ_add,ofQ_neg]
    · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
          hcross j i h.symm,hself,switch_pair_scale_sub,ffSwitchContrastLambda,ofQ_add,ofQ_neg,neg_add,neg_neg,add_comm]
    · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
          hself,hcross i j h,switch_pair_scale_sum,ffSwitchCollectiveLambda,ofQ_add]
    · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
          hcross j i h.symm,hself,switch_pair_scale_sum,ffSwitchCollectiveLambda,ofQ_add,add_comm]

theorem ff_switch_exact_collective_transfer (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let v := D p (V p k i) (V p k j)
    let w := A p (V p k i) (V p k j)
    let a := K p k i
    let c := K p k j
    let l := ffSwitchContrastLambda k
    let m := ffSwitchCollectiveLambda k
    let vs := A p (P p a v) (P p c v)
    let ws := A p (P p a w) (P p c w)
    S p m (R p a vs) = S p l ws := by
    dsimp only
    let v := D p (V p k i) (V p k j)
    let w := A p (V p k i) (V p k j)
    let a := K p k i
    let c := K p k j
    let l := ffSwitchContrastLambda k
    let m := ffSwitchCollectiveLambda k
    obtain ⟨ha,hc,ga,gc⟩ := ff_switch_one_cut_cross p k i j h
    let q := r249Base p k
    have hV : P p q v = v := by
        change P p (r249Base p k) (D p (V p k i) (V p k j)) = _
        rw [omegaHaarCompletion_reminimize_difference,r249_eval_fixed,r249_eval_fixed]
    have hW : P p q w = w := by
        change P p (r249Base p k) (A p (V p k i) (V p k j)) = _
        rw [omegaHaarCompletion_reminimize_add,r249_eval_fixed,r249_eval_fixed]
    have hs (r : F) (x : H p) (hx : P p q x = x) : P p q (S p r x) = S p r x := by
        rw [omegaHaarCompletion_reminimize_scale,hx]
    have hA := switch_equal_on_cut p a q (S p m v) (S p l w) (hs _ _ hV) (hs _ _ hW) (by
        rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
        change S p m (P p (r249Base p k) (P p a v)) = S p l (P p (r249Base p k) (P p a w))
        rw [ha,ga,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm m l])
    have hC := switch_equal_on_cut p c q (S p (-m) v) (S p l w) (hs _ _ hV) (hs _ _ hW) (by
        rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
        change S p (-m) (P p (r249Base p k) (P p c v)) = S p l (P p (r249Base p k) (P p c w))
        rw [hc,gc,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,neg_mul_neg,mul_comm m l])
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale] at hA hC
    change S p m (R p a (A p (P p a v) (P p c v))) = S p l (A p (P p a w) (P p c w))
    rw [ff_switch_disjoint_sum_difference p a c (ff_ew_sibling_actual_disjoint p k i j h)]
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [omegaHaarCompletion_scale_add,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
    have h₀ := congrArg (B p y) hA
    have h₁ := congrArg (B p y) hC
    simp only [omegaHaarCompletion_pair_scale_right,neg_mul] at h₀ h₁
    rw [left_distrib,mul_neg,h₀,h₁]

theorem ff_switch_visible_contrast_leakage (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let v := D p (V p k i) (V p k j)
    let a := K p k i
    let c := K p k j
    let l := ffSwitchContrastLambda k
    let u := P p a v
    let t := P p c v
    let b := A p u t
    let d := D p u t
    B p v d = 𝟘 ∧ B p b d = 𝟘 ∧ B p d d = l*B p v v ∧
        R p a v = A p (D p b v) d := by
    dsimp only
    let v := D p (V p k i) (V p k j)
    let a := K p k i
    let c := K p k j
    let l := ffSwitchContrastLambda k
    let u := P p a v
    let t := P p c v
    let b := A p u t
    let d := D p u t
    obtain ⟨ha,hc,_,_⟩ := ff_switch_one_cut_cross p k i j h
    have hv : P p (r249Base p k) v = v := by
        change P p (r249Base p k) (D p (V p k i) (V p k j)) = _
        rw [omegaHaarCompletion_reminimize_difference,r249_eval_fixed,r249_eval_fixed]
    have hcut (z : H p) : B p v z = B p v (P p (r249Base p k) z) := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,hv]
    have hvi : B p v (V p k i) = -B p v (V p k j) := by
        change B p (D p (V p k i) (V p k j)) (V p k i) =
            -B p (D p (V p k i) (V p k j)) (V p k j)
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
            r249_eval_unit,r249_eval_unit,omegaHaarCompletion_pair_comm p (V p k j) (V p k i),
            neg_add,neg_neg,add_comm]
    have hu : B p v u = l*B p v (V p k i) := by
        rw [hcut u]
        change B p v (P p (r249Base p k) (P p (K p k i) v)) = _
        rw [ha,omegaHaarCompletion_pair_scale_right]
    have ht : B p v t = (-l)*B p v (V p k j) := by
        rw [hcut t]
        change B p v (P p (r249Base p k) (P p (K p k j) v)) = _
        rw [hc,omegaHaarCompletion_pair_scale_right]
    have huv : B p v u = B p v t := by rw [hu,ht,hvi,mul_neg,neg_mul]
    have hUU : B p u u = B p v u := by
        change B p (P p a v) (P p a v) = _
        rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
    have hTT : B p t t = B p v t := by
        change B p (P p c v) (P p c v) = _
        rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
    have hUT : B p u t = 𝟘 :=
        omegaHaarCompletion_reminimize_disjoint_pair_zero p _ _ _ _ (ff_ew_sibling_actual_disjoint p k i j h)
    have hTU := (omegaHaarCompletion_pair_comm p t u).trans hUT
    change B p v d = 𝟘 ∧ B p b d = 𝟘 ∧ B p d d = l*B p v v ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · change B p v (D p u t) = 𝟘
      rw [omegaHaarCompletion_pair_difference_right,huv,add_neg_cancel]
    · change B p (A p u t) (D p u t) = 𝟘
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_right,
          omegaHaarCompletion_pair_difference_right,hUT,hTU,hUU,hTT,huv,neg_zero,add_zero,
          zero_add,add_neg_cancel]
    · change B p (D p u t) (D p u t) = l*B p v (D p (V p k i) (V p k j))
      rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p u,
          omegaHaarCompletion_pair_difference_right p t,omegaHaarCompletion_pair_difference_right p v,
          hUT,hTU,hUU,hTT,hu,ht,neg_zero,add_zero,zero_add,neg_neg,left_distrib,neg_mul,mul_neg]
    · change R p a v = A p (D p b v) d
      unfold omegaHaarCompletion_reflection
      apply omegaHaarCompletion_pair_ext p
      intro y
      change B p y (D p (S p omegaRealTwo u) v) = B p y (A p (D p (A p u t) v) (D p u t))
      simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_add_right,omegaRealTwo_mul_eq_add]
      let U := PE.var o
      let T := PE.var (s o)
      let Y := PE.var (s (s o))
      have hc : polyCheck ((U+U)+ -Y) (((U+T)+ -Y)+(U+ -T)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [B p y u,B p y t,B p y v]) hc

theorem ff_switch_native_lambdas (k : TreeN) :
    let a := inv (r249P k)
    ffSwitchContrastLambda k = ofQ (a*a) ∧
    ffSwitchCollectiveLambda k = ofQ ((a*a)*(a*(r249P k + -(𝟙+𝟙)))) := by
    dsimp only
    let a := inv (r249P k)
    have hP : r249P k = r249M k + 𝟙 := by
        change (natCast (s (s k)) : QStar) = natCast (s k) + 𝟙
        rw [← TreeN.add_one (s k)]
        rw [natCast_add,natCast_one]
    have hi : (r249M k+𝟙)*a = 𝟙 := by
        rw [← hP]
        exact mul_inv_cancel' (omegaNoteArity_ne_zero (s k))
    have ld : ffGapAdjacent k = (a*a)*(r249M k*a) := ff_foil_adjacent_native_lambda k
    unfold ffSwitchContrastLambda ffSwitchCollectiveLambda ffEWSiblingCrossQ
    rw [ld]
    let X := PE.var o
    let Y := PE.var (s o)
    have h₀ : polyCheck
        ((X*X)*(Y*X) + -(-((X*X)*X))) ((X*X)*((Y+PE.one)*X)) = true := by decide +kernel
    have h₁ : polyCheck
        ((X*X)*(Y*X) + -((X*X)*X))
        ((X*X)*(X*((Y+PE.one) + -(PE.one+PE.one)))) = true := by decide +kernel
    have hh := polyCheck_sound (ρ := lookup [a,r249M k]) h₀
    change _ = (a*a)*((r249M k+𝟙)*a) at hh
    rw [hi,mul_one] at hh
    refine ⟨congrArg ofQ hh,?_⟩
    change ofQ ((a*a)*(r249M k*a) + -((a*a)*a)) = ofQ ((a*a)*(a*(r249P k + -(𝟙+𝟙))))
    have he := polyCheck_sound (ρ := lookup [a,r249M k]) h₁
    change _ = (a*a)*(a*((r249M k+𝟙) + -(𝟙+𝟙))) at he
    exact congrArg ofQ (he.trans (congrArg (fun t : QStar => (a*a)*(a*(t + -(𝟙+𝟙)))) hP.symm))

end LocalStar.Rootless
