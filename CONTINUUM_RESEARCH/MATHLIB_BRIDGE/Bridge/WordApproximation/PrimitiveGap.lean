import Bridge.WordApproximation.ActualBank
import Phase3_0153.CrossingResidual
import Phase3_0152.PrimitiveWordSupport
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/18203a69f65f41708fa208fa6ab8cdc8/PrimitiveGap.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.PrimitiveGap.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open CSR CRing TField TreeR LocalStar.Rootless

namespace CNNAComparison.CL72
noncomputable section

local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "R" => omegaHaarCompletion_reflection
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => p3psWord

abbrev Cut := OmegaHaarAnchorIndex

def energy (p : Node) (u : Vec p) : ℝ := realValue (E p u)

theorem energy_self (p : Node) (u : Vec p) : energy p u = pair p u u :=
    congrArg realValue (omegaHaarCompletion_pair_self p u).symm

theorem word_pair (p : Node) (cuts : List Cut) : isometry p (W p cuts) := by
    intro x y
    induction cuts generalizing x y with
    | nil => rfl
    | cons a cuts ih =>
        change pair p (W p cuts (R p a x)) (W p cuts (R p a y)) = _
        rw [ih]
        exact congrArg realValue (omegaHaarCompletion_reflection_pair p a x y)

private theorem reflect_diff (p : Node) (a : Cut) (x y : Vec p) :
    R p a (D p x y) = D p (R p a x) (R p a y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← omegaHaarCompletion_reflection_selfAdjoint p a z (D p x y),
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_reflection_selfAdjoint p a z x,
        omegaHaarCompletion_reflection_selfAdjoint p a z y]

theorem word_difference (p : Node) (cuts : List Cut) (x y : Vec p) :
    W p cuts (D p x y) = D p (W p cuts x) (W p cuts y) := by
    induction cuts generalizing x y with
    | nil => rfl
    | cons a cuts ih =>
        change W p cuts (R p a (D p x y)) = D p (W p cuts (R p a x)) (W p cuts (R p a y))
        rw [reflect_diff,ih]

def commuteWith (p : Node) (q : Cut) (cuts : List Cut) : Prop :=
    ∀ a ∈ cuts, ∀ x, P p q (R p a x) = R p a (P p q x)

theorem commuting_word_read (p : Node) (q : Cut) (cuts : List Cut) (h : commuteWith p q cuts)
    (x : Vec p) : P p q (W p cuts x) = W p cuts (P p q x) := by
    induction cuts generalizing x with
    | nil => rfl
    | cons a cuts ih =>
        change P p q (W p cuts (R p a x)) = W p cuts (R p a (P p q x))
        rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h _ List.mem_cons_self]

theorem difference_split (p : Node) (q : Cut) (U V : Vec p) :
    energy p (D p U V) =
      energy p (D p (P p q U) (P p q V)) + energy p (Q p q (D p U V)) := by
    unfold energy
    rw [← omegaHaarCompletion_reminimize_difference,← real_add]
    exact congrArg realValue (omegaHaarCompletion_reminimize_pythagoras p q (D p U V))

theorem projected_difference_energy (p : Node) (u v : Vec p) (lam : Sc)
    (hu : pair p u u = 1) (hv : pair p v v = 1) (h : pair p u v = t) :
    energy p (D p (S p lam u) (S p lam v)) = 2 * (realValue lam)^2 * (1-t) := by
    rw [energy_self,difference_self]
    unfold pair at hu hv h ⊢
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,real_mul]
    rw [hu,hv,h]
    ring

theorem saturation_requires_full_difference (p : Node) (q : Cut)
    (x y : Vec p) (s t : ℝ) (u v : Vec p) (lam : Sc) (U : Vec p → Vec p)
    (hs : energy p (D p x y) = 2*(1-s))
    (hu : pair p u u = 1) (hv : pair p v v = 1) (hp : pair p u v = t)
    (hU : isometry p U) (hx : P p q (U x) = S p lam u) (hy : P p q (U y) = S p lam v)
    (heq : (realValue lam)^2 * (1-t) = 1-s) :
    Q p q (D p (U x) (U y)) = Z p := by
    have hh := difference_split p q (U x) (U y)
    rw [hx,hy,projected_difference_energy p u v lam hu hv hp] at hh
    have hD : energy p (D p (U x) (U y)) = 2*(1-s) := by
        rw [← hs,energy_self,energy_self,difference_self,difference_self,hU,hU,hU]
    have hz : energy p (Q p q (D p (U x) (U y))) = 0 := by
        rw [hD] at hh
        linarith
    apply eq_zero_of_pair_zero
    rwa [← energy_self]

theorem saturation_iff_full_difference (p : Node) (q : Cut)
    (x y : Vec p) (s t : ℝ) (u v : Vec p) (lam : Sc) (U : Vec p → Vec p)
    (hs : energy p (D p x y) = 2*(1-s))
    (hu : pair p u u = 1) (hv : pair p v v = 1) (hp : pair p u v = t)
    (hU : isometry p U) (hx : P p q (U x) = S p lam u) (hy : P p q (U y) = S p lam v) :
    (realValue lam)^2 * (1-t) = 1-s ↔ Q p q (D p (U x) (U y)) = Z p := by
    refine ⟨saturation_requires_full_difference p q x y s t u v lam U hs hu hv hp hU hx hy,?_⟩
    intro hz
    have hh := difference_split p q (U x) (U y)
    rw [hx,hy,projected_difference_energy p u v lam hu hv hp,hz] at hh
    have hZ : energy p (Z p) = 0 := by
        rw [energy_self]
        unfold pair
        rw [omegaHaarCompletion_pair_zero_right,real_zero]
    have hD : energy p (D p (U x) (U y)) = 2*(1-s) := by
        rw [← hs,energy_self,energy_self,difference_self,difference_self,hU,hU,hU]
    rw [hZ,hD] at hh
    linarith

private theorem read_dark_diff (p : Node) (q : Cut) (x y : Vec p)
    (h : P p q x = P p q y) : P p q (D p x y) = Z p := by
    rw [omegaHaarCompletion_reminimize_difference,h]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl

theorem commuting_word_no_gain (p : Node) (q : Cut) (cuts : List Cut)
    (hcom : commuteWith p q cuts) (x y u v : Vec p) (lam : Sc) (h : P p q x = P p q y)
    (hu : pair p u u = 1) (hv : pair p v v = 1) (hp : pair p u v < 1)
    (hx : P p q (W p cuts x) = S p lam u) (hy : P p q (W p cuts y) = S p lam v) :
    realValue lam = 0 := by
    have he := read_dark_diff p q (W p cuts x) (W p cuts y)
        (by rw [commuting_word_read _ _ _ hcom,commuting_word_read _ _ _ hcom,h])
    rw [omegaHaarCompletion_reminimize_difference,hx,hy] at he
    have ht := projected_difference_energy p u v lam hu hv rfl
    rw [he,energy_self] at ht
    have hz : pair p (Z p) (Z p) = 0 := by
        unfold pair
        rw [omegaHaarCompletion_pair_zero_right,real_zero]
    rw [hz] at ht
    by_contra hne
    have hpos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (sq_pos_of_ne_zero hne)) (sub_pos.2 hp)
    linarith

private theorem eight_ninth_value : realValue (TreeR.ofQ cl48EightNinthQ) = (8:ℝ)/9 := by
  let q3 : QStar := 𝟙 + (𝟙+𝟙)
  have h3 : rationalValue q3 = 3 := by
    unfold q3
    rw [rational_add,rational_add,rational_one]
    norm_num
  have hn : q3 ≠ 𝟘 := by
    intro h
    rw [h,rational_zero] at h3
    norm_num at h3
  have h := congrArg rationalValue (TField.mul_inv_cancel' hn)
  rw [rational_mul,h3,rational_one] at h
  have hi : rationalValue (TField.inv q3) = 1/3 := by linarith only [h]
  rw [real_ofQ]
  change rationalValue (𝟙 + -((𝟙 * TField.inv q3) * (𝟙 * TField.inv q3))) = _
  simp only [rational_add,rational_neg,rational_mul,rational_one,hi]
  norm_num

theorem one_cross_retained (p : Node) (b d : TreeN) (c : Child (r248Arity b)) (tail : R248Word b)
    (hd : TreeN.PathLT b d) (before after : List Cut) (x : Vec p)
    (hcom0 : commuteWith p (r249Deep p b d (c::tail)) before)
    (hcom1 : commuteWith p (r249Deep p b d (c::tail)) after)
    (hx : P p (r249Deep p b d (c::tail)) x = Z p) :
    let q := r249Deep p b d (c::tail)
    let w := before ++ r249Base p b :: after
    energy p (P p q (W p w x)) ≤ ((8:ℝ)/9) * energy p x := by
    dsimp only
    let q := r249Deep p b d (c::tail)
    let X := W p before x
    have hX : P p q X = Z p := by
        unfold X
        rw [commuting_word_read _ _ _ hcom0,hx,p3ps_word_zero]
    have ht := (real_le _ _).1 (cl48_dark_deep_retained_upper p b d c tail hd X hX)
    rw [real_mul,eight_ninth_value] at ht
    change energy p (P p q (R p (r249Base p b) X)) ≤ (8/9:ℝ)*energy p X at ht
    have he : energy p X = energy p x := by
        unfold X; rw [energy_self,energy_self,word_pair p before]
    have eW : W p (before ++ r249Base p b :: after) x = W p after (R p (r249Base p b) X) := by
        unfold p3psWord X
        rw [List.foldl_append]
        rfl
    rw [eW,commuting_word_read _ _ _ hcom1,energy_self,word_pair p after,← energy_self,← he]
    exact ht

theorem one_cross_gain_gap (p : Node) (b d : TreeN) (c : Child (r248Arity b)) (tail : R248Word b)
    (hd : TreeN.PathLT b d) (before after : List Cut) (x y u v : Vec p) (lam : Sc) (s t : ℝ)
    (hcom0 : commuteWith p (r249Deep p b d (c::tail)) before)
    (hcom1 : commuteWith p (r249Deep p b d (c::tail)) after)
    (hSame : P p (r249Deep p b d (c::tail)) x = P p (r249Deep p b d (c::tail)) y)
    (hs : energy p (D p x y) = 2*(1-s))
    (hu : pair p u u = 1) (hv : pair p v v = 1) (ht : pair p u v = t) (htop : t < 1)
    (hx : P p (r249Deep p b d (c::tail)) (W p (before ++ r249Base p b :: after) x) = S p lam u)
    (hy : P p (r249Deep p b d (c::tail)) (W p (before ++ r249Base p b :: after) y) = S p lam v) :
    (realValue lam)^2 ≤ ((8:ℝ)/9) * optimalSquare s t := by
    have hh := one_cross_retained p b d c tail hd before after (D p x y) hcom0 hcom1
        (read_dark_diff _ _ _ _ hSame)
    dsimp only at hh
    rw [word_difference,omegaHaarCompletion_reminimize_difference,hx,hy,
        projected_difference_energy p u v lam hu hv ht,hs] at hh
    unfold optimalSquare
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.2 htop)).2
    linarith

theorem actual_one_cross_gain_gap (p k : Node) (n b d : TreeN)
    (j : Child (r248Arity b)) (tail : R248Word b) (hd : TreeN.PathLT b d)
    (l r z : Child (r248Arity n)) (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z)
    (hq : ffBufferRead k n z = r249Deep p b d (j::tail))
    (before after : List Cut)
    (hcom0 : commuteWith p (ffBufferRead k n z) before)
    (hcom1 : commuteWith p (ffBufferRead k n z) after)
    (a e c f g h : Sc) (hu : a*a+e*e = 𝟙) (hv : g*g+h*h = 𝟙)
    (hw : c*c+f*f = 𝟙) (ts : List Bool) (hm : true ∈ ts)
    (hs : 0 ≤ overlap a e g h) (htop : overlap a e g h < 1) (lam : Sc)
    (hx : P p (ffBufferRead k n z)
        (W p (before ++ r249Base p b :: after) (ffWordReadyInput p k n l r z a e c f)) =
      S p lam (ffWordNativeProduct p k n z a e c f ts))
    (hy : P p (ffBufferRead k n z)
        (W p (before ++ r249Base p b :: after) (ffWordReadyInput p k n l r z g h c f)) =
      S p lam (ffWordNativeProduct p k n z g h c f ts)) :
    (realValue lam)^2 ≤ ((8:ℝ)/9) * optimalSquare (overlap a e g h) (productOverlap a e g h ts) := by
    let x := ffWordReadyInput p k n l r z a e c f
    let y := ffWordReadyInput p k n l r z g h c f
    let u := ffWordNativeProduct p k n z a e c f ts
    let v := ffWordNativeProduct p k n z g h c f ts
    let s := overlap a e g h
    let t := productOverlap a e g h ts
    have hSame : P p (r249Deep p b d (j::tail)) x = P p (r249Deep p b d (j::tail)) y := by
        rw [← hq,ready_read p k n l r z hlz hrz a e c f,ready_read p k n l r z hlz hrz g h c f]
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
    rw [hq] at hcom0 hcom1 hx hy
    exact one_cross_gain_gap p b d j tail hd before after x y u v lam s t
        hcom0 hcom1 hSame hdist huu hvv huv ht hx hy

end
end CNNAComparison.CL72

#print axioms CNNAComparison.CL72.commuting_word_no_gain
#print axioms CNNAComparison.CL72.saturation_requires_full_difference
#print axioms CNNAComparison.CL72.one_cross_retained
#print axioms CNNAComparison.CL72.one_cross_gain_gap

#print axioms CNNAComparison.CL72.actual_one_cross_gain_gap

#print axioms CNNAComparison.CL72.saturation_iff_full_difference
#print axioms CNNAComparison.CL72.energy_self
#print axioms CNNAComparison.CL72.word_pair
#print axioms CNNAComparison.CL72.word_difference
#print axioms CNNAComparison.CL72.commuting_word_read
#print axioms CNNAComparison.CL72.difference_split
#print axioms CNNAComparison.CL72.projected_difference_energy
