import Bridge.WordApproximation.PrimitiveGap
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
import Phase3_0002.Approximation
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/18203a69f65f41708fa208fa6ab8cdc8/MultiCross.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.MultiCross.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open TreeR LocalStar LocalStar.Rootless

namespace CNNAComparison.CL72
noncomputable section

local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => p3psWord
local notation "C" => omegaHaarCompletion_commutator

def responseLength (p : Node) (x : Vec p) : ℝ := Real.sqrt (energy p x)

private theorem c72_energy_nonneg (p : Node) (x : Vec p) : 0 ≤ energy p x := by
    rw [energy_self]
    exact nonneg_self p x

private theorem c72_length_sq (p : Node) (x : Vec p) : responseLength p x ^ 2 = energy p x :=
    Real.sq_sqrt (c72_energy_nonneg p x)

private theorem c72_length_zero (p : Node) : responseLength p (Z p) = 0 := by
    unfold responseLength energy
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right,real_zero,Real.sqrt_zero]

private theorem c72_scaled_pair (p : Node) (c d : Sc) (x y : Vec p) :
    pair p (S p c x) (S p d y) = realValue c*realValue d*pair p x y := by
    unfold pair
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,real_mul,real_mul,mul_assoc]

private theorem c72_sq_pair_le (p : Node) (x y : Vec p) :
    pair p x y ^ 2 ≤ pair p x x * pair p y y := by
    by_cases h : pair p y y = 0
    · have hZ := eq_zero_of_pair_zero p y h
      rw [hZ]
      unfold pair
      rw [omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right,real_zero]
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0),MulZeroClass.mul_zero,_root_.le_refl]
    · let q := pair p y y
      let r := pair p x y
      have hp : 0 < q := lt_of_le_of_ne (nonneg_self p y) (Ne.symm h)
      have hd := nonneg_self p (D p (S p (realInput q) x) (S p (realInput r) y))
      rw [difference_self,c72_scaled_pair,c72_scaled_pair,c72_scaled_pair,
          realInput_spec,realInput_spec] at hd
      have hh : 0 ≤ q*(pair p x x*q-r^2) := by
        convert hd using 1
        unfold q r
        ring
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

private theorem c72_length_triangle (p : Node) (x y : Vec p) :
    responseLength p (A p x y) ≤ responseLength p x + responseLength p y := by
    let a := responseLength p x
    let b := responseLength p y
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hcs := c72_sq_pair_le p x y
    rw [← energy_self p x,← energy_self p y,← c72_length_sq,← c72_length_sq] at hcs
    have hpair : pair p x y ≤ a*b := by
      by_contra! h
      have hpos : 0 ≤ a*b := mul_nonneg ha hb
      nlinarith only [hcs,sq_lt_sq' (show -(pair p x y) < a*b by linarith) h]
    have he : energy p (A p x y) = energy p x + energy p y + 2*pair p x y := by
      rw [energy_self,energy_self,energy_self]
      unfold pair
      simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,real_add]
      rw [omegaHaarCompletion_pair_comm p y x]
      ring
    change Real.sqrt (energy p (A p x y)) ≤ a+b
    refine (Real.sqrt_le_iff).2 ⟨add_nonneg ha hb,?_⟩
    rw [he,← c72_length_sq,← c72_length_sq]
    change a^2+b^2+2*pair p x y ≤ (a+b)^2
    nlinarith only [hpair]

private theorem c72_length_reflect (p : Node) (a : Cut) (x : Vec p) :
    responseLength p (R p a x) = responseLength p x := by
    unfold responseLength
    rw [energy_self,energy_self]
    exact congrArg Real.sqrt (congrArg realValue (omegaHaarCompletion_reflection_pair p a x x))

private theorem c72_add_difference (p : Node) (x y : Vec p) :
    A p y (D p x y) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        CSR.add_comm (omegaHaarCompletion_pair p w y),CSR.add_assoc,CRing.neg_add_cancel,CSR.add_zero]

def crossingDefect (p : Node) (q a : Cut) (x : Vec p) : Vec p :=
    D p (P p q (R p a x)) (R p a (P p q x))

def crossingBudget (p : Node) (q : Cut) : List Cut → Vec p → ℝ
    | [], _ => 0
    | a :: w, x => responseLength p (crossingDefect p q a x) + crossingBudget p q w (R p a x)

theorem c72_word_read_budget (p : Node) (q : Cut) (w : List Cut) (x : Vec p) :
    responseLength p (P p q (W p w x)) ≤ responseLength p (P p q x) + crossingBudget p q w x := by
    induction w generalizing x with
    | nil =>
      change responseLength p (P p q x) ≤ responseLength p (P p q x)+0
      rw [add_zero]
    | cons a w ih =>
      change responseLength p (P p q (W p w (R p a x))) ≤
        responseLength p (P p q x) +
          (responseLength p (crossingDefect p q a x)+crossingBudget p q w (R p a x))
      have ht := c72_length_triangle p (R p a (P p q x)) (crossingDefect p q a x)
      rw [crossingDefect,c72_add_difference,c72_length_reflect] at ht
      exact (ih (R p a x)).trans (by rw [← add_assoc]; exact add_le_add ht (_root_.le_refl _))

private theorem c72_crossing_defect_commutator (p : Node) (q a : Cut) (x : Vec p) :
    crossingDefect p q a x = S p omegaRealTwo (C p q a x) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    apply real_injective
    unfold crossingDefect omegaHaarCompletion_commutator omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale]
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      real_add,real_neg,real_mul]
    ring

private theorem c72_length_scale (p : Node) (t : Sc) (x : Vec p) :
    responseLength p (S p t x) = |realValue t| *responseLength p x := by
    unfold responseLength
    rw [energy_self,energy_self,c72_scaled_pair,Real.sqrt_mul (mul_self_nonneg _),← pow_two,Real.sqrt_sq_eq_abs]

private theorem c72_two_value : realValue omegaRealTwo = 2 := by
    change realValue (𝟙 + 𝟙 : Sc) = _
    rw [real_add,real_one]
    norm_num

private theorem c72_spectral_J_contraction (p : Node) (a q : Cut) (F : R252RankData p a q) (x : Vec p) :
    responseLength p (r252J F x) ≤ responseLength p x := by
    unfold responseLength
    apply Real.sqrt_le_sqrt
    have h := (real_le _ _).1 (p3b_projection_contraction p (r252Support F)
      (r252_support_selfAdjoint F) (r252_support_idem F) x)
    change energy p (r252Support F x) ≤ energy p x at h
    have he := (r252_support_selfAdjoint F x (r252Support F x)).trans
      (congrArg (omegaHaarCompletion_pair p x) (r252_support_idem F x))
    rw [energy_self,show pair p (r252J F x) (r252J F x) =
        pair p (r252Support F x) (r252Support F x)
      from congrArg realValue ((r252_J_pair_support F x x).trans he.symm),← energy_self]
    exact h

def crossingStrength {p : Node} {a q : Cut} (F : R252RankData p q a) : ℝ :=
    2*|realValue (F.r*((𝟙 + -F.l)*F.l))|

theorem c72_letter_crossing_budget (p : Node) (q a : Cut) (F : R252RankData p q a) (x : Vec p) :
    responseLength p (crossingDefect p q a x) ≤ crossingStrength F * responseLength p x := by
    rw [c72_crossing_defect_commutator,r252_C_from_J F,c72_length_scale,c72_length_scale,
        c72_two_value,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    unfold crossingStrength
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (c72_spectral_J_contraction p q a F x)
      (abs_nonneg _)) (by norm_num)

def supportsCrossingWeight (p : Node) (q : Cut) (a : Cut) (c : ℝ) : Prop :=
    0 ≤ c ∧ ∀ x : Vec p, responseLength p (crossingDefect p q a x) ≤ c*responseLength p x

theorem c72_commuting_letter_weight_zero (p : Node) (q a : Cut)
    (h : ∀ x : Vec p, P p q (R p a x) = R p a (P p q x)) :
    supportsCrossingWeight p q a 0 := by
    refine ⟨_root_.le_refl _,fun x => ?_⟩
    rw [crossingDefect,h,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,c72_length_zero,zero_mul]

theorem c72_crossed_letter_weight (p : Node) (q a : Cut) (F : R252RankData p q a) :
    supportsCrossingWeight p q a (crossingStrength F) :=
    ⟨mul_nonneg (by norm_num) (abs_nonneg _),c72_letter_crossing_budget p q a F⟩

private theorem c72_strength_sq (p : Node) (q a : Cut) (F : R252RankData p q a) :
    crossingStrength F ^ 2 = 4*((1-realValue F.l)*realValue F.l) := by
    have h := congrArg realValue F.norm
    simp only [real_mul,real_add,real_one,real_neg] at h
    change realValue F.r*realValue F.r*((1 + -realValue F.l)*realValue F.l) = 1 at h
    unfold crossingStrength
    rw [mul_pow,sq_abs]
    simp only [real_mul,real_add,real_one,real_neg]
    nlinarith only [congrArg (fun x : ℝ => x*((1+ -realValue F.l)*realValue F.l)) h]

theorem c72_crossed_letter_weight_explicit (p : Node) (q a : Cut) (F : R252RankData p q a) :
    supportsCrossingWeight p q a (Real.sqrt (4*((1-realValue F.l)*realValue F.l))) := by
    have h := c72_crossed_letter_weight p q a F
    rwa [← c72_strength_sq p q a F,Real.sqrt_sq h.1]

private theorem c72_commutator_length_symm (p : Node) (q a : Cut) (x : Vec p) :
    responseLength p (C p q a x) = responseLength p (C p a q x) := by
    unfold responseLength omegaHaarCompletion_commutator
    congr 1
    rw [energy_self,energy_self,difference_self,difference_self,
      pair_comm p (P p q (P p a x)) (P p a (P p q x))]
    ring

theorem c72_reverse_crossed_letter_weight (p : Node) (q a : Cut) (F : R252RankData p a q) :
    supportsCrossingWeight p q a (Real.sqrt (4*((1-realValue F.l)*realValue F.l))) := by
    obtain ⟨hb,h⟩ := c72_crossed_letter_weight_explicit p a q F
    refine ⟨hb,fun x => ?_⟩
    have hh := h x
    rw [c72_crossing_defect_commutator,c72_length_scale] at hh
    rw [c72_crossing_defect_commutator,c72_length_scale,c72_commutator_length_symm]
    exact hh

theorem c72_non_crossed_letter_weight (p : Node) (q a : Cut)
    (h₁ : ¬ R251Cross q a) (h₂ : ¬ R251Cross a q) :
    supportsCrossingWeight p q a 0 := by
    obtain ⟨tests,_,h,hzero⟩ := p3ps_cut_pair p q a
    apply c72_commuting_letter_weight_zero
    intro x
    refine p3ps_commutes_reflection p q a x (h x ?_)
    rw [hzero h₁ h₂]
    intro v hv
    exact (List.not_mem_nil hv).elim

def totalCrossingWeight (w : List (Cut × ℝ)) : ℝ := (w.map Prod.snd).sum

private theorem c72_total_weight_nonneg (p : Node) (q : Cut) (w : List (Cut × ℝ))
    (h : ∀ a ∈ w, supportsCrossingWeight p q a.1 a.2) : 0 ≤ totalCrossingWeight w := by
    induction w with
    | nil => exact _root_.le_refl _
    | cons a w ih =>
      change 0 ≤ a.2+totalCrossingWeight w
      exact add_nonneg (h a List.mem_cons_self).1 (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem c72_word_crossing_budget_explicit (p : Node) (q : Cut)
    (w : List (Cut × ℝ)) (h : ∀ a ∈ w, supportsCrossingWeight p q a.1 a.2) (x : Vec p) :
    crossingBudget p q (w.map Prod.fst) x ≤ totalCrossingWeight w * responseLength p x := by
    induction w generalizing x with
    | nil =>
      change 0 ≤ 0 * responseLength p x
      rw [zero_mul]
    | cons a w ih =>
      change responseLength p (crossingDefect p q a.1 x) +
        crossingBudget p q (w.map Prod.fst) (R p a.1 x) ≤
          (a.2+totalCrossingWeight w)*responseLength p x
      rw [add_mul]
      apply add_le_add ((h a List.mem_cons_self).2 x)
      have hh := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (R p a.1 x)
      rwa [c72_length_reflect] at hh

theorem c72_multi_cross_retained (p : Node) (q : Cut) (w : List (Cut × ℝ))
    (h : ∀ a ∈ w, supportsCrossingWeight p q a.1 a.2) (x : Vec p) (hx : P p q x = Z p) :
    energy p (P p q (W p (w.map Prod.fst) x)) ≤ totalCrossingWeight w ^ 2 * energy p x := by
    have hh := c72_word_read_budget p q (w.map Prod.fst) x
    rw [hx,c72_length_zero,zero_add] at hh
    have hh := hh.trans (c72_word_crossing_budget_explicit p q w h x)
    have h0 := Real.sqrt_nonneg (energy p (P p q (W p (w.map Prod.fst) x)))
    have hh2 := pow_le_pow_left₀ h0 hh (2:ℕ)
    unfold responseLength at hh2
    rw [mul_pow,Real.sq_sqrt (c72_energy_nonneg p x),Real.sq_sqrt (c72_energy_nonneg p _)] at hh2
    exact hh2

theorem c72_multi_cross_gain (p : Node) (q : Cut) (w : List (Cut × ℝ))
    (h : ∀ a ∈ w, supportsCrossingWeight p q a.1 a.2)
    (x y u v : Vec p) (lam : Sc) (s t : ℝ)
    (hSame : P p q x = P p q y) (hs : energy p (D p x y) = 2*(1-s))
    (hu : pair p u u = 1) (hv : pair p v v = 1) (ht : pair p u v = t) (htop : t < 1)
    (hx : P p q (W p (w.map Prod.fst) x) = S p lam u)
    (hy : P p q (W p (w.map Prod.fst) y) = S p lam v) :
    (realValue lam)^2 ≤ totalCrossingWeight w ^ 2 * optimalSquare s t := by
    have hDark : P p q (D p x y) = Z p := by
      rw [omegaHaarCompletion_reminimize_difference,hSame]
      exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl
    have hh := c72_multi_cross_retained p q w h (D p x y) hDark
    rw [word_difference,omegaHaarCompletion_reminimize_difference,hx,hy,
      projected_difference_energy p u v lam hu hv ht,hs] at hh
    unfold optimalSquare
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.2 htop)).2
    linarith only [hh]

theorem c72_multi_cross_no_saturation_below_unit (p : Node) (q : Cut) (w : List (Cut × ℝ))
    (h : ∀ a ∈ w, supportsCrossingWeight p q a.1 a.2) (hbudget : totalCrossingWeight w < 1)
    (x : Vec p) (hx : P p q x = Z p) (hne : energy p x ≠ 0) :
    energy p (P p q (W p (w.map Prod.fst) x)) < energy p x := by
    have hb := c72_total_weight_nonneg p q w h
    have he : 0 < energy p x := lt_of_le_of_ne (c72_energy_nonneg p x) (Ne.symm hne)
    have hb2 : totalCrossingWeight w ^ 2 < 1 := by nlinarith only [hb,hbudget]
    exact (c72_multi_cross_retained p q w h x hx).trans_lt ((mul_lt_mul_of_pos_right hb2 he).trans_eq (one_mul _))

private theorem c72_length_difference_triangle (p : Node) (x y : Vec p) :
    responseLength p (D p x y) ≤ responseLength p x + responseLength p y := by
    have hc := c72_length_triangle p x (S p (-𝟙) y)
    rw [c72_length_scale,real_neg,real_one,abs_neg,abs_one,one_mul] at hc
    have he : A p x (S p (-𝟙) y) = D p x y := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,CRing.neg_mul,CSR.one_mul]
    rwa [he] at hc

theorem c72_multi_cross_approx_gain (p : Node) (q : Cut) (w : List (Cut × ℝ))
    (h : ∀ a ∈ w, supportsCrossingWeight p q a.1 a.2) (x y u v : Vec p)
    (hSame : P p q x = P p q y) (lam : Sc) (e₀ e₁ : ℝ)
    (hx : responseLength p (D p (S p lam u) (P p q (W p (w.map Prod.fst) x))) ≤ e₀)
    (hy : responseLength p (D p (S p lam v) (P p q (W p (w.map Prod.fst) y))) ≤ e₁) :
    responseLength p (D p (S p lam u) (S p lam v)) ≤
      totalCrossingWeight w*responseLength p (D p x y) + (e₀+e₁) := by
    let x' := P p q (W p (w.map Prod.fst) x)
    let y' := P p q (W p (w.map Prod.fst) y)
    let u' := S p lam u
    let v' := S p lam v
    have he : A p (D p x' y') (D p (D p u' x') (D p v' y')) = D p u' v' := by
      apply omegaHaarCompletion_pair_ext p
      intro z
      apply real_injective
      simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,real_add,real_neg]
      ring
    have hDark : P p q (D p x y) = Z p := by
      rw [omegaHaarCompletion_reminimize_difference,hSame]
      exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl
    have hmove := c72_word_read_budget p q (w.map Prod.fst) (D p x y)
    rw [hDark,c72_length_zero,zero_add,word_difference,omegaHaarCompletion_reminimize_difference] at hmove
    have hD : responseLength p (D p x' y') ≤ totalCrossingWeight w*responseLength p (D p x y) :=
      hmove.trans (c72_word_crossing_budget_explicit p q w h (D p x y))
    have herr := (c72_length_difference_triangle p (D p u' x') (D p v' y')).trans (add_le_add hx hy)
    have htri := c72_length_triangle p (D p x' y') (D p (D p u' x') (D p v' y'))
    rw [he] at htri
    exact htri.trans (add_le_add hD herr)

theorem c72_multi_cross_approx_floor_at_optimum (p : Node) (q : Cut) (w : List (Cut × ℝ))
    (h : ∀ a ∈ w, supportsCrossingWeight p q a.1 a.2) (x y u v : Vec p)
    (hSame : P p q x = P p q y) (lam : Sc)
    (hopt : responseLength p (D p (S p lam u) (S p lam v)) = responseLength p (D p x y))
    (e₀ e₁ : ℝ)
    (hx : responseLength p (D p (S p lam u) (P p q (W p (w.map Prod.fst) x))) ≤ e₀)
    (hy : responseLength p (D p (S p lam v) (P p q (W p (w.map Prod.fst) y))) ≤ e₁) :
    (1-totalCrossingWeight w)*responseLength p (D p x y) ≤ e₀+e₁ := by
    have hh := c72_multi_cross_approx_gain p q w h x y u v hSame lam e₀ e₁ hx hy
    rw [hopt] at hh
    linarith only [hh]

theorem c72_actual_multi_cross_gain (p k : Node) (n : TreeN)
    (l r z : Child (r248Arity n)) (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z)
    (w : List (Cut × ℝ))
    (hbudget : ∀ b ∈ w, supportsCrossingWeight p (ffBufferRead k n z) b.1 b.2)
    (a e c f g h : Sc) (hu : a*a+e*e = 𝟙) (hv : g*g+h*h = 𝟙)
    (hw : c*c+f*f = 𝟙) (ts : List Bool) (hm : true ∈ ts)
    (hs : 0 ≤ overlap a e g h) (htop : overlap a e g h < 1) (lam : Sc)
    (hx : P p (ffBufferRead k n z)
        (W p (w.map Prod.fst) (ffWordReadyInput p k n l r z a e c f)) =
      S p lam (ffWordNativeProduct p k n z a e c f ts))
    (hy : P p (ffBufferRead k n z)
        (W p (w.map Prod.fst) (ffWordReadyInput p k n l r z g h c f)) =
      S p lam (ffWordNativeProduct p k n z g h c f ts)) :
    (realValue lam)^2 ≤ totalCrossingWeight w ^ 2 *
        optimalSquare (overlap a e g h) (productOverlap a e g h ts) := by
    let x := ffWordReadyInput p k n l r z a e c f
    let y := ffWordReadyInput p k n l r z g h c f
    let u := ffWordNativeProduct p k n z a e c f ts
    let v := ffWordNativeProduct p k n z g h c f ts
    let s := overlap a e g h
    let t := productOverlap a e g h ts
    have hSame : P p (ffBufferRead k n z) x = P p (ffBufferRead k n z) y := by
      rw [ready_read p k n l r z hlz hrz a e c f,ready_read p k n l r z hlz hrz g h c f]
    obtain ⟨hxx,hyy,hxy⟩ := input_gram p k n l r z hlr hlz hrz a e c f g h hu hv hw
    have hdist : energy p (D p x y) = 2*(1-s) := by
      rw [energy_self,difference_self,hxx,hyy,hxy]
      change (3:ℝ)+3-2*(2+s) = _
      ring
    have huu : pair p u u = 1 := by
      rw [← energy_self]
      exact (congrArg realValue (ff_wb_native_product_energy p k n z a e c f hu hw ts)).trans real_one
    have hvv : pair p v v = 1 := by
      rw [← energy_self]
      exact (congrArg realValue (ff_wb_native_product_energy p k n z g h c f hv hw ts)).trans real_one
    have huv : pair p u v = t := by
      unfold pair u v t productOverlap
      rw [ff_wd_native_pair,hw]
    have ht : t < 1 := (product_overlap_bounds a e g h ts hs htop.le hm).2.trans_lt htop
    exact c72_multi_cross_gain p (ffBufferRead k n z) w hbudget x y u v lam s t
      hSame hdist huu hvv huv ht hx hy

end
end CNNAComparison.CL72

#print axioms CNNAComparison.CL72.c72_word_read_budget
#print axioms CNNAComparison.CL72.c72_crossed_letter_weight_explicit
#print axioms CNNAComparison.CL72.c72_multi_cross_retained
#print axioms CNNAComparison.CL72.c72_multi_cross_gain
#print axioms CNNAComparison.CL72.c72_multi_cross_no_saturation_below_unit

#print axioms CNNAComparison.CL72.c72_multi_cross_approx_gain
#print axioms CNNAComparison.CL72.c72_actual_multi_cross_gain

#print axioms CNNAComparison.CL72.c72_reverse_crossed_letter_weight
#print axioms CNNAComparison.CL72.c72_non_crossed_letter_weight


#print axioms CNNAComparison.CL72.c72_multi_cross_approx_floor_at_optimum
