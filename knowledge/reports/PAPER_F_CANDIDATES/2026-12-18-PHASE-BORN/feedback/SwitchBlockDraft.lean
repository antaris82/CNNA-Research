import SwitchPhaseDraft
import Phase3_0117.FiniteResponseWordSpan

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

def ffSwitchBlockBasis (p : N) (k : TreeN) (i j : J k) : List (H p) :=
    let v := D p (V p k i) (V p k j)
    [V p k i,V p k j,P p (K p k i) v,P p (K p k j) v]

def ffSwitchAlphabet (p : N) (k : TreeN) (i j : J k) : List OmegaHaarAnchorIndex :=
    [r249Base p k,K p k i,K p k j]

private theorem block_pair_injective (p : N) (a q : OmegaHaarAnchorIndex) (u v : H p)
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

private theorem block_inverse_lambda (k : TreeN) :
    ofQ (r249P k*r249P k)*ffSwitchContrastLambda k = 𝟙 := by
    rw [(ff_switch_native_lambdas k).1,← ofQ_mul]
    rw [mul_mul_mul_comm (r249P k) (r249P k) (inv (r249P k)) (inv (r249P k)),
        mul_inv_cancel' (show r249P k ≠ 𝟘 from omegaNoteArity_ne_zero (s k)),mul_one,ofQ_one]

private theorem block_scaled_proj
    (p : N) (a q : OmegaHaarAnchorIndex) (u v e : H p) (l t r : F)
    (hu : P p q u = u) (hv : P p q v = v)
    (hl : P p q (P p a v) = S p l e) (ht : P p q (P p a u) = S p t e)
    (hr : r*l = 𝟙) :
    P p a u = S p (t*r) (P p a v) := by
    have hv' : P p q (S p (t*r) v) = S p (t*r) v := by rw [omegaHaarCompletion_reminimize_scale,hv]
    have he := block_pair_injective p a q u (S p (t*r) v) hu hv' (by
        rw [ht,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
            hl,omegaHaarCompletion_scale_mul,mul_assoc,hr,mul_one])
    rw [omegaHaarCompletion_reminimize_scale] at he
    exact he

theorem ff_switch_block_child_table (p : N) (k : TreeN) (i j : J k) (h : i ≠ j) :
    let v := D p (V p k i) (V p k j)
    let u := P p (K p k i) v
    let t := P p (K p k j) v
    let r := ofQ (r249P k*r249P k)
    let a := ofQ (ffGapAdjacent k)
    let c := ofQ (ffEWSiblingCrossQ k)
    P p (K p k i) (V p k i) = S p (a*r) u ∧
    P p (K p k i) (V p k j) = S p (c*r) u ∧
    P p (K p k j) (V p k i) = S p (c*(-r)) t ∧
    P p (K p k j) (V p k j) = S p (a*(-r)) t := by
    dsimp only
    let v := D p (V p k i) (V p k j)
    let q := r249Base p k
    let r := ofQ (r249P k*r249P k)
    have hr : r*ffSwitchContrastLambda k = 𝟙 := block_inverse_lambda k
    have hr' : (-r)*(-ffSwitchContrastLambda k) = 𝟙 := by rw [neg_mul_neg,hr]
    have hv : P p q v = v := by
        change P p (r249Base p k) (D p (V p k i) (V p k j)) = _
        rw [omegaHaarCompletion_reminimize_difference,r249_eval_fixed,r249_eval_fixed]
    have hs (i : J k) :
        P p q (P p (K p k i) (V p k i)) = S p (ofQ (ffGapAdjacent k)) (V p k i) := by
        change P p (r249Base p k) _ = _
        rw [ff_mc_sibling_compressed,r249_amp_selected,mul_one]
    have hc (i j : J k) (h : i ≠ j) :
        P p q (P p (K p k i) (V p k j)) = S p (ofQ (ffEWSiblingCrossQ k)) (V p k i) := by
        change P p (r249Base p k) _ = _
        rw [ff_mc_sibling_compressed,r249_amp_other k j i h,ff_ew_sibling_cross_coefficient]
    have hl := ff_switch_one_cut_cross p k i j h
    exact ⟨block_scaled_proj p _ q _ v _ _ _ r (r249_eval_fixed p k [] i) hv hl.1 (hs i) hr,
        block_scaled_proj p _ q _ v _ _ _ r (r249_eval_fixed p k [] j) hv hl.1 (hc i j h) hr,
        block_scaled_proj p _ q _ v _ _ _ (-r) (r249_eval_fixed p k [] i) hv hl.2.1 (hc j i h.symm) hr',
        block_scaled_proj p _ q _ v _ _ _ (-r) (r249_eval_fixed p k [] j) hv hl.2.1 (hs j) hr'⟩

private theorem block_project_span (p : N) (a : OmegaHaarAnchorIndex) (L : List (H p))
    (h : ∀ x ∈ L, CL21Span p L (P p a x)) {x : H p} (hx : CL21Span p L x) :
    CL21Span p L (P p a x) := by
    induction hx with
    | zero => rw [omegaHaarCompletion_reminimize_zero]; exact .zero
    | generator hm => exact h _ hm
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_reminimize_add]; exact .add h₁ h₂
    | neg _ ih => rw [omegaHaarCompletion_reminimize_neg]; exact .neg ih
    | scale r _ ih => rw [omegaHaarCompletion_reminimize_scale]; exact .scale r ih

theorem ff_switch_block_project_closed (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (a : OmegaHaarAnchorIndex) (ha : a ∈ ffSwitchAlphabet p k i j)
    {x : H p} (hx : CL21Span p (ffSwitchBlockBasis p k i j) x) :
    CL21Span p (ffSwitchBlockBasis p k i j) (P p a x) := by
    let v := D p (V p k i) (V p k j)
    let u := P p (K p k i) v
    let t := P p (K p k j) v
    let L := ffSwitchBlockBasis p k i j
    have gi : CL21Span p L (V p k i) := .generator (by simp [L,ffSwitchBlockBasis])
    have gj : CL21Span p L (V p k j) := .generator (by simp [L,ffSwitchBlockBasis])
    have gu : CL21Span p L u := .generator (by simp [L,ffSwitchBlockBasis,u,v])
    have gt : CL21Span p L t := .generator (by simp [L,ffSwitchBlockBasis,t,v])
    have h₀ := ff_switch_one_cut_cross p k i j h
    have h₁ := ff_switch_block_child_table p k i j h
    apply block_project_span p a L _ hx
    intro y hy
    change a ∈ [r249Base p k,K p k i,K p k j] at ha
    change y ∈ [V p k i,V p k j,u,t] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hy
    rcases ha with hq | hi | hj
    · subst a
      rcases hy with he | he | he | he
      · rw [he,r249_eval_fixed]; exact gi
      · rw [he,r249_eval_fixed]; exact gj
      · rw [he,h₀.1]; exact .scale _ gi
      · rw [he,h₀.2.1]; exact .scale _ gj
    · subst a
      rcases hy with he | he | he | he
      · rw [he,h₁.1]; exact .scale _ gu
      · rw [he,h₁.2.1]; exact .scale _ gu
      · rw [he]; change CL21Span p L (P p (K p k i) (P p (K p k i) v))
        rw [omegaHaarCompletion_reminimize_idem]; exact gu
      · rw [he]; change CL21Span p L (P p (K p k i) (P p (K p k j) v))
        rw [omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (ff_ew_sibling_actual_disjoint p k i j h)]
        exact .zero
    · subst a
      rcases hy with he | he | he | he
      · rw [he,h₁.2.2.1]; exact .scale _ gt
      · rw [he,h₁.2.2.2]; exact .scale _ gt
      · rw [he]; change CL21Span p L (P p (K p k j) (P p (K p k i) v))
        rw [omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (ff_ew_sibling_actual_disjoint p k j i h.symm)]
        exact .zero
      · rw [he]; change CL21Span p L (P p (K p k j) (P p (K p k j) v))
        rw [omegaHaarCompletion_reminimize_idem]; exact gt

theorem ff_switch_block_reflect_closed (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (a : OmegaHaarAnchorIndex) (ha : a ∈ ffSwitchAlphabet p k i j)
    {x : H p} (hx : CL21Span p (ffSwitchBlockBasis p k i j) x) :
    CL21Span p (ffSwitchBlockBasis p k i j) (R p a x) := by
    unfold omegaHaarCompletion_reflection omegaHaarCompletion_difference
    exact .add (.scale _ (ff_switch_block_project_closed p k i j h a ha hx)) (.neg hx)

theorem ff_switch_block_words_closed (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (L : List OmegaHaarAnchorIndex) (hL : ∀ a ∈ L, a ∈ ffSwitchAlphabet p k i j)
    {x : H p} (hx : CL21Span p (ffSwitchBlockBasis p k i j) x) :
    CL21Span p (ffSwitchBlockBasis p k i j) (p3psWord p L x) := by
    induction L generalizing x with
    | nil => exact hx
    | cons a L ih =>
        change CL21Span p _ (p3psWord p L (R p a x))
        exact ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
            (ff_switch_block_reflect_closed p k i j h a (hL a (List.mem_cons_self ..)) hx)

private theorem block_reflect_to_project (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    S p (ofQ (eps TreeN.one : QStar)) (A p (R p a x) x) = P p a x := by
    unfold omegaHaarCompletion_reflection
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        add_assoc,neg_add_cancel,add_zero,← mul_assoc,mul_comm (ofQ (eps TreeN.one : QStar)),
        r165Two_half,one_mul]

theorem ff_switch_block_minimal (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (T : H p → Prop) (hz : T (Z p))
    (ha : ∀ x y, T x → T y → T (A p x y))
    (hn : ∀ x, T x → T (omegaHaarCompletion_neg p x))
    (hs : ∀ (r : F) x, T x → T (S p r x))
    (hr : ∀ a ∈ ffSwitchAlphabet p k i j, ∀ x, T x → T (R p a x))
    (hv : T (D p (V p k i) (V p k j))) {x : H p}
    (hx : CL21Span p (ffSwitchBlockBasis p k i j) x) : T x := by
    let v := D p (V p k i) (V p k j)
    let u := P p (K p k i) v
    let t := P p (K p k j) v
    let r := ofQ (r249P k*r249P k)
    have hQ : r249Base p k ∈ ffSwitchAlphabet p k i j := by simp [ffSwitchAlphabet]
    have hA : K p k i ∈ ffSwitchAlphabet p k i j := by simp [ffSwitchAlphabet]
    have hB : K p k j ∈ ffSwitchAlphabet p k i j := by simp [ffSwitchAlphabet]
    have hp (a : OmegaHaarAnchorIndex) (hm : a ∈ ffSwitchAlphabet p k i j) (y : H p) (hy : T y) :
        T (P p a y) := by
        rw [← block_reflect_to_project]
        exact hs _ _ (ha _ _ (hr a hm y hy) hy)
    have hu : T u := hp _ hA v hv
    have ht : T t := hp _ hB v hv
    have hU := hs r _ (hp _ hQ u hu)
    have hT := hs (-r) _ (hp _ hQ t ht)
    have he := ff_switch_one_cut_cross p k i j h
    have hri : r*ffSwitchContrastLambda k = 𝟙 := block_inverse_lambda k
    change T (S p r (P p (r249Base p k) (P p (K p k i) v))) at hU
    change T (S p (-r) (P p (r249Base p k) (P p (K p k j) v))) at hT
    rw [he.1,omegaHaarCompletion_scale_mul,hri,omegaHaarCompletion_scale_one] at hU
    rw [he.2.1,omegaHaarCompletion_scale_mul,neg_mul_neg,hri,omegaHaarCompletion_scale_one] at hT
    induction hx with
    | zero => exact hz
    | generator hm =>
        rename_i y
        change y ∈ [V p k i,V p k j,u,t] at hm
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with he | he | he | he
        · rw [he]; exact hU
        · rw [he]; exact hT
        · rw [he]; exact hu
        · rw [he]; exact ht
    | add _ _ h₁ h₂ => exact ha _ _ h₁ h₂
    | neg _ ih => exact hn _ ih
    | scale c _ ih => exact hs c _ ih

private theorem block_pair_zero (p : N) (L : List (H p)) (z : H p)
    (h : ∀ x ∈ L, B p z x = 𝟘) {x : H p} (hx : CL21Span p L x) :
    B p z x = 𝟘 := by
    induction hx with
    | zero => exact omegaHaarCompletion_pair_zero_right p z
    | generator hm => exact h _ hm
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_pair_add_right,h₁,h₂,add_zero]
    | neg _ ih => rw [omegaHaarCompletion_pair_neg_right,ih,neg_zero]
    | scale r _ ih => rw [omegaHaarCompletion_pair_scale_right,ih,mul_zero]

theorem ff_switch_block_third_cut_breaks (p : N) (k : TreeN) (i j m : J k)
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m)
    (hk : TreeN.PathLT (s (s o)) (s k)) :
    let w := A p (V p k i) (V p k j)
    CL21Span p (ffSwitchBlockBasis p k i j) w ∧
        ¬ CL21Span p (ffSwitchBlockBasis p k i j) (R p (K p k m) w) := by
    dsimp only
    let L := ffSwitchBlockBasis p k i j
    let ei := V p k i
    let ej := V p k j
    let em := V p k m
    let w := A p ei ej
    let v := D p ei ej
    let c := ofQ (-inv (r249M k))
    let z := D p (S p c w) (S p (𝟙+c) em)
    let q := r249Base p k
    have hz : P p q z = z := by
        change P p (r249Base p k) (D p (S p c (A p (V p k i) (V p k j))) (S p (𝟙+c) (V p k m))) = _
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            r249_eval_fixed,r249_eval_fixed,r249_eval_fixed]
    have hzi : B p z ei = 𝟘 := by
        change B p (D p (S p c (A p (V p k i) (V p k j))) (S p (𝟙+c) (V p k m))) (V p k i) = _
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_left,r249_eval_unit,
            ff_ew_sibling_visible_gram p k j i hij.symm,ff_ew_sibling_visible_gram p k m i him.symm]
        change c*(𝟙+c) + -((𝟙+c)*c) = 𝟘
        rw [mul_comm c (𝟙+c),add_neg_cancel]
    have hzj : B p z ej = 𝟘 := by
        change B p (D p (S p c (A p (V p k i) (V p k j))) (S p (𝟙+c) (V p k m))) (V p k j) = _
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_left,r249_eval_unit,
            ff_ew_sibling_visible_gram p k i j hij,ff_ew_sibling_visible_gram p k m j hjm.symm]
        change c*(c+𝟙) + -((𝟙+c)*c) = 𝟘
        rw [add_comm c 𝟙,mul_comm c (𝟙+c),add_neg_cancel]
    have hzm : B p z em = c*(c+c) + -(𝟙+c) := by
        change B p (D p (S p c (A p (V p k i) (V p k j))) (S p (𝟙+c) (V p k m))) (V p k m) = _
        rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_left,r249_eval_unit,
            ff_ew_sibling_visible_gram p k i m him,ff_ew_sibling_visible_gram p k j m hjm,mul_one]
    have hQ (y : H p) : B p z y = B p z (P p q y) := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,hz]
    have hl := ff_switch_one_cut_cross p k i j hij
    have hL : ∀ y ∈ L, B p z y = 𝟘 := by
        intro y hy
        change y ∈ [ei,ej,P p (K p k i) v,P p (K p k j) v] at hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with he | he | he | he
        · rw [he]; exact hzi
        · rw [he]; exact hzj
        · rw [he,hQ (P p (K p k i) v)]
          change B p z (P p (r249Base p k) (P p (K p k i) v)) = _
          rw [hl.1,omegaHaarCompletion_pair_scale_right,hzi,mul_zero]
        · rw [he,hQ (P p (K p k j) v)]
          change B p z (P p (r249Base p k) (P p (K p k j) v)) = _
          rw [hl.2.1,omegaHaarCompletion_pair_scale_right,hzj,mul_zero]
    have hM : (𝟙+𝟙 : QStar) < r249M k := by
        have h : (natCast (s (s o)) : QStar) < natCast (s k) := TOField.natCast_lt hk
        rw [show (s (s o)) = TreeN.one+TreeN.one from rfl,natCast_add,natCast_one] at h
        exact h
    have h2 : (𝟘 : QStar) < 𝟙+𝟙 :=
        TOField.lt_trans TOField.zero_lt_one
            (TOField.lt_add_of_pos_right (x := (𝟙 : QStar)) TOField.zero_lt_one)
    let r := inv (r249M k)
    have hM0 := TOField.lt_trans h2 hM
    have hr : 𝟘 < r := TOField.inv_pos hM0
    have hri : r*r249M k = 𝟙 := inv_mul_cancel' (LocalStar.ne_zero_of_pos hM0)
    have hr2 : r+r < 𝟙 := by
        have h := TOField.mul_lt_mul_of_pos_left hr hM
        rw [left_distrib,mul_one,hri] at h
        exact h
    have hD : (𝟘 : QStar) < 𝟙 + -(r+r) := by
        have h := TOField.add_lt_add_right (-(r+r)) hr2
        rwa [add_neg_cancel] at h
    have hS : (𝟘 : QStar) < 𝟙+r :=
        TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right hr)
    have hZ : B p z em ≠ 𝟘 := by
        rw [hzm]
        change ofQ (-r)*(ofQ (-r)+ofQ (-r)) + -(𝟙+ofQ (-r)) ≠ 𝟘
        rw [← ofQ_add,← ofQ_mul,← ofQ_one,← ofQ_add,← ofQ_neg,← ofQ_add]
        intro h
        have he : (-r)*((-r)+(-r)) + -(𝟙+(-r)) = 𝟘 :=
            ofQ_injective (h.trans ofQ_zero.symm)
        let X := PE.var o
        have hcert : polyCheck ((-X)*((-X)+(-X)) + -(PE.one+(-X)))
            (-((PE.one+X)*(PE.one+ -(X+X)))) = true := by decide +kernel
        have hf := polyCheck_sound (ρ := lookup [r]) hcert
        change (-r)*((-r)+(-r)) + -(𝟙+(-r)) = -((𝟙+r)*(𝟙 + -(r+r))) at hf
        rw [hf] at he
        have hpos := TOField.mul_pos hS hD
        apply LocalStar.ne_zero_of_pos hpos
        have h' := congrArg Neg.neg he
        rwa [neg_neg,neg_zero] at h'
    have hcross (a : J k) (ha : m ≠ a) :
        P p q (P p (K p k m) (V p k a)) = S p (ofQ (ffEWSiblingCrossQ k)) em := by
        change P p (r249Base p k) _ = _
        rw [ff_mc_sibling_compressed,r249_amp_other k a m ha,ff_ew_sibling_cross_coefficient]
    have hw : CL21Span p L w :=
        .add (.generator (by simp [L,ffSwitchBlockBasis,ei])) (.generator (by simp [L,ffSwitchBlockBasis,ej]))
    refine ⟨hw,?_⟩
    intro ht
    have hrw := block_pair_zero p L z hL ht
    have hwzero := block_pair_zero p L z hL hw
    change B p z (R p (K p k m) w) = 𝟘 at hrw
    rw [omegaHaarCompletion_pair_reflection_right,hwzero,neg_zero,add_zero,hQ (P p (K p k m) w)] at hrw
    have hbeta : (ofQ (ffEWSiblingCrossQ k) : F) ≠ 𝟘 := by
        let a := inv (r249P k)
        have ha : 𝟘 < a := TOField.inv_pos (omegaNoteArity_positive (s k))
        intro he
        have hc : -((a*a)*a) = 𝟘 := ofQ_injective (he.trans ofQ_zero.symm)
        have hn := congrArg Neg.neg hc
        rw [neg_neg,neg_zero] at hn
        exact LocalStar.ne_zero_of_pos (TOField.mul_pos (TOField.mul_pos ha ha) ha) hn
    have ht2 : omegaRealTwo ≠ 𝟘 := by
        intro he
        have hhalf := r165Two_half
        rw [he,zero_mul] at hhalf
        exact TreeR.lt_irrefl _ (hhalf ▸ (show (𝟘 : F) < 𝟙 from TreeR.zero_lt_one))
    have hh : P p q (P p (K p k m) w) =
        A p (S p (ofQ (ffEWSiblingCrossQ k)) em) (S p (ofQ (ffEWSiblingCrossQ k)) em) := by
        change P p q (P p (K p k m) (A p (V p k i) (V p k j))) = _
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
            hcross i him.symm,hcross j hjm.symm]
    rw [hh,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ← omegaRealTwo_mul_eq_add] at hrw
    exact hZ (TreeR.eq_zero_of_mul_eq_zero_of_ne hbeta
        (TreeR.eq_zero_of_mul_eq_zero_of_ne ht2 (TreeR.eq_zero_of_mul_eq_zero_of_ne ht2 hrw)))

private theorem block_pair_read_equal (p : N) (L : List (H p)) (x y : H p)
    (h : ∀ a ∈ L, B p a x = B p a y) {a : H p} (ha : CL21Span p L a) :
    B p a x = B p a y := by
    induction ha with
    | zero => rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_left]
    | generator hm => exact h _ hm
    | add _ _ h₁ h₂ =>
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,h₁,h₂]
    | neg _ ih => rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_left,ih]
    | scale r _ ih =>
      rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,ih]

theorem ff_switch_block_reads_no_forcing (p : N) (k : TreeN) (i j : J k) (h : i ≠ j)
    (L : List OmegaHaarAnchorIndex) (hL : ∀ a ∈ L, a ∈ ffSwitchAlphabet p k i j)
    (x y : H p) (hxy : ∀ a ∈ ffSwitchBlockBasis p k i j, B p a x = B p a y) :
    ∀ a ∈ ffSwitchBlockBasis p k i j, B p a (p3psWord p L x) = B p a (p3psWord p L y) := by
    induction L generalizing x y with
    | nil => exact hxy
    | cons a L ih =>
      change ∀ b ∈ ffSwitchBlockBasis p k i j,
          B p b (p3psWord p L (R p a x)) = B p b (p3psWord p L (R p a y))
      apply ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))
      intro b hb
      rw [← omegaHaarCompletion_reflection_selfAdjoint,← omegaHaarCompletion_reflection_selfAdjoint]
      exact block_pair_read_equal p _ x y hxy
          (ff_switch_block_reflect_closed p k i j h a (hL a (List.mem_cons_self ..)) (.generator hb))

end LocalStar.Rootless
