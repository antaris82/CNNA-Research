import Rootless_Global.G741LabelledDtNReconstruction
-- CL-31 (claim b841d5ee6bae49b6bef4eb70835e0b81): accepted candidate DtNPerturbation.lean, body verbatim; integrated as native module Phase3_0212.DtNPerturbation.

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

/-! ### Finite list helpers -/

private theorem c31_abs_sumL (l : List α) (f : α → Q) :
    abs (sumL l f) ≤ sumL l (fun x => abs (f x)) := by
  induction l with
  | nil => rw [sumL_nil, sumL_nil, abs_zero]; exact TOField.le_refl _
  | cons a l ih => exact TOField.le_trans (abs_add _ _) (TOField.add_le_add_left _ ih)

private theorem c31_sumL_const (l : List α) (c : Q) :
    sumL l (fun _ => c) = cn (countL l) * c := by
  induction l with
  | nil => exact (zero_mul c).symm
  | cons a l ih =>
      change c + sumL l (fun _ => c) = (𝟙 + cn (countL l)) * c
      rw [ih, right_distrib, one_mul]

/-- Finite maximum of a function on a list (zero on the empty list). -/
def c31Max (l : List α) (f : α → Q) : Q :=
  match l with
  | [] => 𝟘
  | a :: l => if f a ≤ c31Max l f then c31Max l f else f a

theorem c31_le_max (l : List α) (f : α → Q) (x : α) (hx : InL x l) : f x ≤ c31Max l f := by
  induction l with
  | nil => exact hx.elim
  | cons a l ih =>
      unfold c31Max
      by_cases h : f a ≤ c31Max l f
      · rw [ite_eq_left h]
        cases hx with
        | inl e => rw [e]; exact h
        | inr hx => exact ih hx
      · rw [ite_eq_right h]
        cases hx with
        | inl e => rw [e]; exact TOField.le_refl _
        | inr hx => exact TOField.le_trans (ih hx) (TOField.le_of_lt h)

theorem c31_max_le (l : List α) (f : α → Q) (c : Q) (hc : 𝟘 ≤ c)
    (h : ∀ x, InL x l → f x ≤ c) : c31Max l f ≤ c := by
  induction l with
  | nil => exact hc
  | cons a l ih =>
      unfold c31Max
      have ihl := ih (fun x hx => h x (Or.inr hx))
      by_cases ha : f a ≤ c31Max l f
      · rw [ite_eq_left ha]; exact ihl
      · rw [ite_eq_right ha]; exact h a (Or.inl rfl)

theorem c31_max_nonneg (l : List α) (f : α → Q) : 𝟘 ≤ c31Max l f := by
  induction l with
  | nil => exact TOField.le_refl _
  | cons a l ih =>
      unfold c31Max
      by_cases ha : f a ≤ c31Max l f
      · rw [ite_eq_left ha]; exact ih
      · rw [ite_eq_right ha]; exact TOField.le_of_lt (TOField.lt_of_le_of_lt ih ha)

/-! ### Exact perturbation identity on a finite index list -/

/-- If `D G = I` and `Ghat M = I` on `R`, then `Ghat - G = Ghat (D - M) G` entrywise on `R`. -/
theorem c31_inverse_difference {ι : Type} [DecidableEq ι] (R : List ι) (hR : NodupL R)
    (G D M Gh : ι → ι → Q)
    (hDG : ∀ v t, InL v R → InL t R → sumL R (fun w => D v w * G w t) = pt t v)
    (hGM : ∀ s w, InL s R → InL w R → sumL R (fun v => Gh s v * M v w) = pt w s)
    (s t : ι) (hs : InL s R) (ht : InL t R) :
    Gh s t + -G s t =
      sumL R (fun v => Gh s v * sumL R (fun w => (D v w + -M v w) * G w t)) := by
  have h1 : sumL R (fun v => Gh s v * sumL R (fun w => D v w * G w t)) = Gh s t := by
    rw [sumL_congr (g := fun v => Gh s v * pt t v) (fun v hv => by rw [hDG v t hv ht])]
    exact sumL_mul_pt hR ht _
  have h2 : sumL R (fun v => Gh s v * sumL R (fun w => M v w * G w t)) = G s t := by
    calc
      _ = sumL R (fun v => sumL R (fun w => Gh s v * (M v w * G w t))) :=
          sumL_congr (fun v _ => (sumL_mul_left _ _ _).symm)
      _ = sumL R (fun w => sumL R (fun v => Gh s v * (M v w * G w t))) := sumL_swap _ _ _
      _ = sumL R (fun w => sumL R (fun v => Gh s v * M v w) * G w t) := by
          apply sumL_congr; intro w _
          rw [← sumL_mul_right]
          exact sumL_congr (fun v _ => (mul_assoc _ _ _).symm)
      _ = sumL R (fun w => G w t * pt s w) := by
          apply sumL_congr; intro w hw
          rw [hGM s w hs hw, mul_comm, pt_comm]
      _ = G s t := sumL_mul_pt hR hs _
  calc
    Gh s t + -G s t =
        sumL R (fun v => Gh s v * sumL R (fun w => D v w * G w t)) +
          -sumL R (fun v => Gh s v * sumL R (fun w => M v w * G w t)) := by rw [h1, h2]
    _ = _ := by
      rw [← sumL_neg, ← sumL_add]
      apply sumL_congr; intro v _
      rw [← mul_neg, ← left_distrib, ← sumL_neg, ← sumL_add]
      congr 1
      apply sumL_congr; intro w _
      rw [right_distrib, neg_mul]

/-! ### Series-free perturbation bound -/

private theorem c31_lt_cancel_pos {a b c : Q} (hc : 𝟘 < c) (h : c * a < c * b) : a < b :=
  (TOField.lt_or_le a b).elim id
    (fun hba => absurd h (TOField.not_lt_of_le (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hc) hba)))

/-- **Perturbation bound without series.** Let `D G = I` and `Ghat M = I` on the duplicate-free
list `R` of `r` labels, `0 <= G <= Dd` entrywise, and `|D - M| <= eps` entrywise. With
`a = r^2 Dd eps`, if `a (2 Dd + 1) < 1` then every entry satisfies `2 |Ghat - G| < 1`. -/
theorem c31_perturbation_half {ι : Type} [DecidableEq ι] (R : List ι) (hR : NodupL R)
    (G D M Gh : ι → ι → Q) (Dd eps : Q)
    (hDG : ∀ v t, InL v R → InL t R → sumL R (fun w => D v w * G w t) = pt t v)
    (hGM : ∀ s w, InL s R → InL w R → sumL R (fun v => Gh s v * M v w) = pt w s)
    (hG0 : ∀ w t, InL w R → InL t R → 𝟘 ≤ G w t)
    (hGD : ∀ w t, InL w R → InL t R → G w t ≤ Dd)
    (hD0 : 𝟘 ≤ Dd) (heps : 𝟘 ≤ eps)
    (hE : ∀ v w, InL v R → InL w R → abs (D v w + -M v w) ≤ eps)
    (hsmall : ((cn (countL R) * cn (countL R)) * Dd * eps) * (Dd + Dd + 𝟙) < 𝟙) :
    ∀ s t, InL s R → InL t R → (𝟙 + 𝟙) * abs (Gh s t + -G s t) < 𝟙 := by
  let r := cn (countL R)
  let a := (r * r) * Dd * eps
  let e := fun s t => abs (Gh s t + -G s t)
  let x := c31Max R (fun s => c31Max R (fun t => e s t))
  have hr0 : 𝟘 ≤ r := TOField.natCast_nonneg _
  have hx0 : 𝟘 ≤ x := c31_max_nonneg _ _
  have ha0 : 𝟘 ≤ a := TOField.mul_nonneg (TOField.mul_nonneg (TOField.mul_nonneg hr0 hr0) hD0) heps
  have hex : ∀ s t, InL s R → InL t R → e s t ≤ x := fun s t hs ht =>
    TOField.le_trans (c31_le_max R (fun t => e s t) t ht) (c31_le_max R (fun s => c31Max R (fun t => e s t)) s hs)
  -- entrywise inequality e <= a (Dd + x)
  have hentry : ∀ s t, InL s R → InL t R → e s t ≤ a * (Dd + x) := by
    intro s t hs ht
    let K := r * (eps * Dd)
    have hinner : ∀ v, InL v R → abs (sumL R (fun w => (D v w + -M v w) * G w t)) ≤ K := by
      intro v hv
      refine TOField.le_trans (c31_abs_sumL _ _) ?_
      have h1 : sumL R (fun w => abs ((D v w + -M v w) * G w t)) ≤ sumL R (fun _ => eps * Dd) := by
        apply sumL_le; intro w hw
        rw [abs_mul, abs_of_zero_le (hG0 w t hw ht)]
        exact TOField.mul_le_mul (abs_nonneg _) (hE v w hv hw) (hG0 w t hw ht) (hGD w t hw ht)
      rw [c31_sumL_const] at h1
      exact h1
    have hgh : ∀ v, InL v R → abs (Gh s v) ≤ Dd + x := by
      intro v hv
      refine TOField.le_trans (abs_le_abs_add_abs_sub (Gh s v) (G s v)) ?_
      rw [abs_of_zero_le (hG0 s v hs hv)]
      exact TOField.add_le_add (hGD s v hs hv) (hex s v hs hv)
    have hK0 : 𝟘 ≤ K := TOField.mul_nonneg hr0 (TOField.mul_nonneg heps hD0)
    change abs (Gh s t + -G s t) ≤ _
    rw [c31_inverse_difference R hR G D M Gh hDG hGM s t hs ht]
    refine TOField.le_trans (c31_abs_sumL _ _) ?_
    have h2 : sumL R (fun v => abs (Gh s v * sumL R (fun w => (D v w + -M v w) * G w t))) ≤
        sumL R (fun _ => (Dd + x) * K) := by
      apply sumL_le; intro v hv
      rw [abs_mul]
      exact TOField.mul_le_mul (abs_nonneg _) (hgh v hv) (abs_nonneg _) (hinner v hv)
    refine TOField.le_trans h2 (TOField.le_of_eq ?_)
    rw [c31_sumL_const]
    change r * ((Dd + x) * (r * (eps * Dd))) = ((r * r) * Dd * eps) * (Dd + x)
    rw [mul_comm ((r * r) * Dd * eps), mul_left_comm r (Dd + x), ← mul_assoc r r, mul_comm eps Dd,
      ← mul_assoc (r * r) Dd eps]
  have hxle : x ≤ a * (Dd + x) := by
    have hc : 𝟘 ≤ a * (Dd + x) := TOField.mul_nonneg ha0
      (by have h := TOField.add_le_add hD0 hx0; rw [zero_add] at h; exact h)
    exact c31_max_le R _ _ hc (fun s hs => c31_max_le R _ _ hc (fun t ht => hentry s t hs ht))
  -- 1 - a > 0
  have ha1 : a < 𝟙 := by
    refine TOField.lt_of_le_of_lt ?_ hsmall
    have h1 : (𝟙 : Q) ≤ Dd + Dd + 𝟙 := by
      have h := TOField.add_le_add_right 𝟙 (TOField.add_le_add hD0 hD0)
      rw [zero_add, zero_add] at h; exact h
    have h2 := TOField.mul_le_mul_of_nonneg_left ha0 h1
    rw [mul_one] at h2; exact h2
  have hpos : 𝟘 < 𝟙 + -a := by
    have h := TOField.add_lt_add_right (-a) ha1
    rw [add_neg_cancel] at h; exact h
  -- (1 - a) x <= a Dd
  have hx1 : (𝟙 + -a) * x ≤ a * Dd := by
    have h := TOField.add_le_add_right (-(a * x)) hxle
    rw [left_distrib a Dd x, add_assoc, add_neg_cancel, add_zero] at h
    rw [right_distrib, one_mul, neg_mul]; exact h
  have hfin : (𝟙 + 𝟙) * x < 𝟙 := by
    apply c31_lt_cancel_pos hpos
    rw [mul_one]
    have h2 : (𝟙 + -a) * ((𝟙 + 𝟙) * x) ≤ a * Dd + a * Dd := by
      rw [mul_left_comm, right_distrib, one_mul]
      exact TOField.add_le_add hx1 hx1
    refine TOField.lt_of_le_of_lt h2 ?_
    have h3 := TOField.add_lt_add_right (-a) hsmall
    rw [left_distrib, left_distrib, mul_one, add_assoc (a * Dd + a * Dd), add_neg_cancel, add_zero] at h3
    exact h3
  intro s t hs ht
  have h := TOField.mul_le_mul_of_nonneg_left
    (show (𝟘 : Q) ≤ 𝟙 + 𝟙 from TOField.le_of_lt (by
      have h := TOField.add_lt_add_left 𝟙 (TOField.zero_lt_one (K := Q))
      rw [add_zero] at h; exact TOField.lt_trans TOField.zero_lt_one h)) (hex s t hs ht)
  exact TOField.lt_of_le_of_lt h hfin

/-! ### Integer recovery -/

private theorem c31_two_pos : (𝟘 : Q) < 𝟙 + 𝟙 := by
  have h := TOField.add_lt_add_left 𝟙 (TOField.zero_lt_one (K := Q))
  rw [add_zero] at h; exact TOField.lt_trans TOField.zero_lt_one h

private theorem c31_cast_close (m n : TreeN) (h : abs (cn m + -cn n) < 𝟙) : m = n := by
  rcases TreeN.lt_or_eq_or_gt m n with hmn | e | hnm
  · have hle := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hmn)
    change 𝟙 + cn m ≤ cn n at hle
    have h1 : 𝟙 ≤ cn n + -cn m := by
      have hh := TOField.add_le_add_right (-cn m) hle
      rw [add_assoc, add_neg_cancel, add_zero] at hh; exact hh
    rw [abs_sub_comm] at h
    exact absurd h (TOField.not_lt_of_le (TOField.le_trans h1 (le_abs_self _)))
  · exact e
  · have hle := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hnm)
    change 𝟙 + cn n ≤ cn m at hle
    have h1 : 𝟙 ≤ cn m + -cn n := by
      have hh := TOField.add_le_add_right (-cn n) hle
      rw [add_assoc, add_neg_cancel, add_zero] at hh; exact hh
    exact absurd h (TOField.not_lt_of_le (TOField.le_trans h1 (le_abs_self _)))

/-- Nearest-count uniqueness: two counts within distance `1/2` of the same value agree. -/
theorem c31_round_unique (x : Q) (m n : TreeN)
    (hm : (𝟙 + 𝟙) * abs (x + -cn m) < 𝟙) (hn : (𝟙 + 𝟙) * abs (x + -cn n) < 𝟙) : m = n := by
  apply c31_cast_close
  have ht : abs (cn m + -cn n) ≤ abs (x + -cn m) + abs (x + -cn n) := by
    have h := abs_sub_le (cn m) x (cn n)
    rw [abs_sub_comm (cn m) x] at h; exact h
  have h2 : (𝟙 + 𝟙) * abs (cn m + -cn n) < (𝟙 + 𝟙) * 𝟙 := by
    refine TOField.lt_of_le_of_lt (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt c31_two_pos) ht) ?_
    rw [left_distrib, mul_one]
    exact TOField.add_lt_add_of_lt_of_le hm (TOField.le_of_lt hn)
  exact c31_lt_cancel_pos c31_two_pos h2

/-! ### The actual labelled Green/DtN pair -/

section Actual
variable {ι : Type} [DecidableEq ι]

private theorem c31_countP_le {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x, InL x l → p x = true → q x = true) : TreeN.PathLE (countP p l) (countP q l) := by
  induction l with
  | nil => exact TreeN.le_refl _
  | cons y l ih =>
      have ih' := ih (fun x hx => h x (Or.inr hx))
      unfold countP
      cases hp : p y <;> cases hq : q y
      · exact ih'
      · exact TreeN.le_trans ih' (TreeN.le_of_lt (TreeN.lt_succ_self _))
      · exact absurd (h y (Or.inl rfl) hp) (by rw [hq]; exact Bool.false_ne_true)
      · exact TreeN.PathLE.succ_le _ _ ih'

/-- Green entries are bounded by the anchor distance of the second terminal. -/
theorem c31_green_le_distance (a s t : OmegaNode TreeN.zero) :
    TreeN.PathLE (r190CommonAnchorEdges a s t) (omegaComputedDistance a t) := by
  rw [← r190CommonAnchorEdges_diagonal a t]
  apply c31_countP_le
  intro e he _
  exact memB_true he

theorem c31_actual_left_inverse (a : ι) (R : List ι) (haR : ¬ InL a R) (hR : NodupL R)
    (f : ι → OmegaNode TreeN.zero) (hf : Function.Injective f) (s w : ι)
    (hs : InL s R) (hw : InL w R) :
    sumL R (fun v => r197LabelGreen a f s v * r197LabelDtN a (a :: R) (Or.inl rfl) f v w) = pt w s := by
  have hwa : w ≠ a := fun e => haR (e ▸ hw)
  have h := r197LabelGreen_action a (a :: R) (Or.inl rfl) ⟨haR, hR⟩ f hf s w (Or.inr hs) hwa
  rw [sumL_cons] at h
  have h0 : r197LabelGreen a f s a = 𝟘 := r190Green_anchor_zero (f a) (f s)
  rw [h0, zero_mul, zero_add] at h
  exact h

theorem c31_actual_right_inverse (a : ι) (R : List ι) (haR : ¬ InL a R) (hR : NodupL R)
    (f : ι → OmegaNode TreeN.zero) (hf : Function.Injective f) (v t : ι)
    (hv : InL v R) (ht : InL t R) :
    sumL R (fun w => r197LabelDtN a (a :: R) (Or.inl rfl) f v w * r197LabelGreen a f w t) = pt t v := by
  rw [← pt_comm v t, ← c31_actual_left_inverse a R haR hR f hf t v ht hv]
  apply sumL_congr; intro w hw
  rw [mul_comm, r197LabelDtN_symm a (a :: R) (Or.inl rfl) f v w (Or.inr hv) (Or.inr hw)]
  unfold r197LabelGreen
  rw [omegaGreenUnitColumn_symmetric_unconditional (f a) (f w) (f t)]

/-- **Noisy DtN, integer recovery.** For any supplied left inverse `Ghat` of a noisy matrix `M`
on the nonanchor labels `R` (`r = |R|`), entrywise `|D - M| <= eps` with the actual reduced DtN
`D`, terminal depths at most `Dd` and `r^2 Dd eps (2 Dd + 1) < 1`, every entry of `Ghat` lies
within `1/2` of the actual common anchor edge count, which is the unique count with that property. -/
theorem c31_actual_noisy_recovery (a : ι) (R : List ι) (haR : ¬ InL a R) (hR : NodupL R)
    (f : ι → OmegaNode TreeN.zero) (hf : Function.Injective f) (Dd : TreeN)
    (hd : ∀ t, InL t R → TreeN.PathLE (omegaComputedDistance (f a) (f t)) Dd)
    (M Gh : ι → ι → Q) (eps : Q) (heps : 𝟘 ≤ eps)
    (hGM : ∀ s w, InL s R → InL w R → sumL R (fun v => Gh s v * M v w) = pt w s)
    (hE : ∀ v w, InL v R → InL w R →
      abs (r197LabelDtN a (a :: R) (Or.inl rfl) f v w + -M v w) ≤ eps)
    (hsmall : ((cn (countL R) * cn (countL R)) * cn Dd * eps) * (cn Dd + cn Dd + 𝟙) < 𝟙)
    (s t : ι) (hs : InL s R) (ht : InL t R) :
    (𝟙 + 𝟙) * abs (Gh s t + -cn (r190CommonAnchorEdges (f a) (f s) (f t))) < 𝟙 ∧
      ∀ m : TreeN, (𝟙 + 𝟙) * abs (Gh s t + -cn m) < 𝟙 →
        m = r190CommonAnchorEdges (f a) (f s) (f t) := by
  have hbound := c31_perturbation_half R hR (r197LabelGreen a f) (r197LabelDtN a (a :: R) (Or.inl rfl) f)
    M Gh (cn Dd) eps
    (fun v t hv ht => c31_actual_right_inverse a R haR hR f hf v t hv ht) hGM
    (fun w t _ _ => by unfold r197LabelGreen; rw [r190Green_common_edge_count]; exact TOField.natCast_nonneg _)
    (fun w t _ ht => by
      unfold r197LabelGreen; rw [r190Green_common_edge_count]
      exact TOField.natCast_le (TreeN.le_trans (c31_green_le_distance _ _ _) (hd t ht)))
    (TOField.natCast_nonneg _) heps hE hsmall s t hs ht
  have he : r197LabelGreen a f s t = cn (r190CommonAnchorEdges (f a) (f s) (f t)) :=
    r190Green_common_edge_count _ _ _
  rw [he] at hbound
  exact ⟨hbound, fun m hm => c31_round_unique _ m _ hm hbound⟩

/-- **Stability of the labelled reconstruction.** Two admissible models (injective labellings with
terminal depths at most `Dd`) whose actual reduced DtN entries differ by at most `eta` on the
nonanchor labels, with `r^2 Dd^2 eta < 1`, have identical common anchor edge counts and identical
labelled DtN matrices on `a :: R`. -/
theorem c31_actual_models_coincide (a : ι) (R : List ι) (haR : ¬ InL a R) (hR : NodupL R)
    (f g : ι → OmegaNode TreeN.zero) (hf : Function.Injective f) (hg : Function.Injective g)
    (Dd : TreeN)
    (hdf : ∀ t, InL t R → TreeN.PathLE (omegaComputedDistance (f a) (f t)) Dd)
    (hdg : ∀ t, InL t R → TreeN.PathLE (omegaComputedDistance (g a) (g t)) Dd)
    (eta : Q)
    (hE : ∀ v w, InL v R → InL w R →
      abs (r197LabelDtN a (a :: R) (Or.inl rfl) g v w + -r197LabelDtN a (a :: R) (Or.inl rfl) f v w) ≤ eta)
    (hsmall : ((cn (countL R) * cn (countL R)) * (cn Dd * cn Dd)) * eta < 𝟙) :
    (∀ s t, InL s R → InL t R →
      r190CommonAnchorEdges (f a) (f s) (f t) = r190CommonAnchorEdges (g a) (g s) (g t)) ∧
    (∀ s t, InL s (a :: R) → InL t (a :: R) →
      r197LabelDtN a (a :: R) (Or.inl rfl) f s t = r197LabelDtN a (a :: R) (Or.inl rfl) g s t) := by
  let L := a :: R
  have hL : NodupL L := ⟨haR, hR⟩
  let Gf := r197LabelGreen a f
  let Gg := r197LabelGreen a g
  let Df := r197LabelDtN a L (Or.inl rfl) f
  let Dg := r197LabelDtN a L (Or.inl rfl) g
  have hcount : ∀ s t, InL s R → InL t R →
      r190CommonAnchorEdges (f a) (f s) (f t) = r190CommonAnchorEdges (g a) (g s) (g t) := by
    intro s t hs ht
    let r := cn (countL R)
    have hr0 : 𝟘 ≤ r := TOField.natCast_nonneg _
    have hD0 : (𝟘 : Q) ≤ cn Dd := TOField.natCast_nonneg _
    have hGf : ∀ s v, InL v R → 𝟘 ≤ Gf s v ∧ Gf s v ≤ cn Dd := fun s v hv => by
      change 𝟘 ≤ omegaGreenUnitColumn _ _ _ ∧ omegaGreenUnitColumn _ _ _ ≤ _
      rw [r190Green_common_edge_count]
      exact ⟨TOField.natCast_nonneg _, TOField.natCast_le (TreeN.le_trans (c31_green_le_distance _ _ _) (hdf v hv))⟩
    have hGg : ∀ w t, InL t R → 𝟘 ≤ Gg w t ∧ Gg w t ≤ cn Dd := fun w t ht => by
      change 𝟘 ≤ omegaGreenUnitColumn _ _ _ ∧ omegaGreenUnitColumn _ _ _ ≤ _
      rw [r190Green_common_edge_count]
      exact ⟨TOField.natCast_nonneg _, TOField.natCast_le (TreeN.le_trans (c31_green_le_distance _ _ _) (hdg t ht))⟩
    have hid := c31_inverse_difference R hR Gg Dg Df Gf
      (fun v t hv ht => c31_actual_right_inverse a R haR hR g hg v t hv ht)
      (fun s w hs hw => c31_actual_left_inverse a R haR hR f hf s w hs hw) s t hs ht
    have hb : abs (Gf s t + -Gg s t) < 𝟙 := by
      rw [hid]
      refine TOField.lt_of_le_of_lt (c31_abs_sumL _ _) ?_
      have h1 : sumL R (fun v => abs (Gf s v * sumL R (fun w => (Dg v w + -Df v w) * Gg w t))) ≤
          sumL R (fun _ => cn Dd * (r * (eta * cn Dd))) := by
        apply sumL_le; intro v hv
        rw [abs_mul, abs_of_zero_le (hGf s v hv).1]
        refine TOField.mul_le_mul (hGf s v hv).1 (hGf s v hv).2 (abs_nonneg _) ?_
        refine TOField.le_trans (c31_abs_sumL _ _) ?_
        have h2 : sumL R (fun w => abs ((Dg v w + -Df v w) * Gg w t)) ≤ sumL R (fun _ => eta * cn Dd) := by
          apply sumL_le; intro w hw
          rw [abs_mul, abs_of_zero_le (hGg w t ht).1]
          exact TOField.mul_le_mul (abs_nonneg _) (hE v w hv hw) (hGg w t ht).1 (hGg w t ht).2
        rw [c31_sumL_const] at h2; exact h2
      refine TOField.lt_of_le_of_lt h1 ?_
      rw [c31_sumL_const]
      have he : r * (cn Dd * (r * (eta * cn Dd))) = ((r * r) * (cn Dd * cn Dd)) * eta := by
        rw [mul_left_comm (cn Dd) r, ← mul_assoc r r, mul_comm eta (cn Dd), ← mul_assoc (cn Dd) (cn Dd) eta,
          ← mul_assoc (r * r)]
      rw [he]; exact hsmall
    apply c31_cast_close
    change abs (Gf s t + -Gg s t) < 𝟙 at hb
    unfold Gf Gg r197LabelGreen at hb
    rw [r190Green_common_edge_count, r190Green_common_edge_count] at hb
    exact hb
  refine ⟨hcount, ?_⟩
  intro s t hs ht
  apply r197Green_agreement_DtN a L (Or.inl rfl) hL f g hf hg _ s t hs ht
  intro i j hi hj
  unfold r197LabelGreen
  cases hi with
  | inl e => subst e; rw [omegaGreenUnitColumn_self_zero, omegaGreenUnitColumn_self_zero]
  | inr hi =>
    cases hj with
    | inl e => subst e; rw [r190Green_anchor_zero, r190Green_anchor_zero]
    | inr hj => rw [r190Green_common_edge_count, r190Green_common_edge_count, hcount i j hi hj]

end Actual

end Rootless
end LocalStar
