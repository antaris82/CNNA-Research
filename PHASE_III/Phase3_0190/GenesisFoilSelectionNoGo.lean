import TreeAnalysis.CompletionCharacterization
import TreeAnalysis.ApartnessStrength
import Phase3_0189.GenesisDRPExclusiveRecord

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

variable {K : Type} [TOField K]

theorem ff_foil_completion_no_new_values (F G : TreeR K → TreeR K)
    (hF : TreeR.RatSeqContinuous F) (hG : TreeR.RatSeqContinuous G)
    (h : ∀ q : K, F (TreeR.ofQ q) = G (TreeR.ofQ q)) : F = G :=
  TreeR.eq_of_ratSeqContinuous hF hG h

theorem ff_foil_fibre_no_selection {X M : Type} (read : X → M) (out : X → Bool)
    (x y : X) (hr : read x = read y) (ho : out x ≠ out y) :
    ¬ ∃ S : M → Bool, ∀ z, S (read z) = out z := by
  intro h
  obtain ⟨S, hS⟩ := h
  exact ho ((hS x).symm.trans ((congrArg S hr).trans (hS y)))

def ffFoilDyadicPoint (k j : TreeN) : K := TField.natCast j * TOField.eps k

theorem ff_foil_dyadic_step (k j : TreeN) :
    TOField.abs ((ffFoilDyadicPoint (K := K) k (TreeN.succ j)) +
      -ffFoilDyadicPoint (K := K) k j) = TOField.eps k := by
  unfold ffFoilDyadicPoint
  rw [show TField.natCast (K := K) (TreeN.succ j) = 𝟙 + TField.natCast j from rfl,
    right_distrib,one_mul,add_assoc,add_neg_cancel,add_zero,TOField.abs_of_pos (TOField.eps_pos k)]

theorem ff_foil_dyadic_in_unit (k j : TreeN) (hj : TreeN.PathLE j (twoPow k)) :
    (𝟘 : K) ≤ ffFoilDyadicPoint k j ∧ ffFoilDyadicPoint (K := K) k j ≤ 𝟙 := by
  unfold ffFoilDyadicPoint
  refine ⟨TOField.mul_nonneg (TOField.natCast_nonneg j) (TOField.eps_nonneg k), ?_⟩
  have h := TOField.mul_le_mul_of_nonneg_right (TOField.eps_nonneg (K := K) k)
    (TOField.natCast_le (K := K) hj)
  rw [TOField.natCast_twoPow_mul_eps] at h
  exact h

theorem ff_foil_arbitrarily_fine_label_flip (label : K → Bool)
    (he : label 𝟘 ≠ label 𝟙) (k : TreeN) :
    ∃ x y : K, 𝟘 ≤ x ∧ x ≤ 𝟙 ∧ 𝟘 ≤ y ∧ y ≤ 𝟙 ∧
      TOField.abs (y + -x) = TOField.eps k ∧ label x ≠ label y := by
  have h : label (ffFoilDyadicPoint (K := K) k TreeN.zero) ≠
      label (ffFoilDyadicPoint (K := K) k (twoPow k)) := by
    unfold ffFoilDyadicPoint
    rw [show TField.natCast (K := K) TreeN.zero = 𝟘 from rfl,zero_mul,TOField.natCast_twoPow_mul_eps]
    exact he
  obtain ⟨j,hj,hflip⟩ := ff_drp_binary_label_must_flip (twoPow k)
    (fun j => label (ffFoilDyadicPoint (K := K) k j)) h
  have hx := ff_foil_dyadic_in_unit (K := K) k j (TreeN.le_of_lt hj)
  have hy := ff_foil_dyadic_in_unit (K := K) k (TreeN.succ j) (TreeN.succ_le_of_lt hj)
  exact ⟨_,_,hx.1,hx.2,hy.1,hy.2,ff_foil_dyadic_step k j,hflip⟩

theorem ff_foil_no_uniformly_stable_calibrated_label (label : K → Bool)
    (he : label 𝟘 ≠ label 𝟙) :
    ¬ ∃ k : TreeN, ∀ x y : K, 𝟘 ≤ x → x ≤ 𝟙 → 𝟘 ≤ y → y ≤ 𝟙 →
      TOField.abs (y + -x) ≤ TOField.eps k → label x = label y := by
  intro h
  obtain ⟨k,hs⟩ := h
  obtain ⟨x,y,hx,hx',hy,hy',hd,hflip⟩ := ff_foil_arbitrarily_fine_label_flip label he k
  exact hflip (hs x y hx hx' hy hy' (by rw [hd]; exact TOField.le_refl _))

def ffFoilLabelScalar (b : Bool) : K := if b then 𝟙 else 𝟘

theorem ff_foil_distinct_labels_unit_gap (b c : Bool) (h : b ≠ c) :
    TOField.abs (ffFoilLabelScalar (K := K) b + -ffFoilLabelScalar (K := K) c) = 𝟙 := by
  cases b with
  | false =>
      cases c with
      | false => exact (h rfl).elim
      | true =>
          change TOField.abs ((𝟘 : K) + -𝟙) = 𝟙
          rw [zero_add,TOField.abs_neg,TOField.abs_of_pos TOField.zero_lt_one]
  | true =>
      cases c with
      | false =>
          change TOField.abs ((𝟙 : K) + -𝟘) = 𝟙
          rw [neg_zero,add_zero,TOField.abs_of_pos TOField.zero_lt_one]
      | true => exact (h rfl).elim

theorem ff_foil_no_equicontinuous_sharp_limit (value : TreeN → K → K)
    (label : K → Bool) (he : label 𝟘 ≠ label 𝟙) (k : TreeN) (e : K)
    (he3 : e+(e+e) < 𝟙)
    (hc : ∀ n x y, 𝟘 ≤ x → x ≤ 𝟙 → 𝟘 ≤ y → y ≤ 𝟙 →
        TOField.abs (y + -x) ≤ TOField.eps k →
        TOField.abs (value n x + -value n y) ≤ e)
    (hl : ∀ x, 𝟘 ≤ x → x ≤ 𝟙 → ∃ m : TreeN, ∀ n, TreeN.PathLE m n →
        TOField.abs (ffFoilLabelScalar (K := K) (label x) + -value n x) ≤ e) : False := by
  obtain ⟨x,y,hx,hx',hy,hy',hd,hflip⟩ := ff_foil_arbitrarily_fine_label_flip label he k
  obtain ⟨m,hm⟩ := hl x hx hx'
  obtain ⟨r,hr⟩ := hl y hy hy'
  let n := TreeN.maxN m r
  have h₁ := hm n (TreeN.le_maxN_left m r)
  have h₂ := hc n x y hx hx' hy hy' (by rw [hd]; exact TOField.le_refl _)
  have h₃ : TOField.abs (value n y + -ffFoilLabelScalar (K := K) (label y)) ≤ e := by
    rw [TOField.abs_sub_comm]
    exact hr n (TreeN.le_maxN_right m r)
  have hh : TOField.abs (ffFoilLabelScalar (K := K) (label x) + -ffFoilLabelScalar (K := K) (label y)) ≤ e+(e+e) :=
    TOField.le_trans (TOField.abs_sub_le _ (value n x) _)
      (TOField.add_le_add h₁ (TOField.le_trans (TOField.abs_sub_le _ (value n y) _) (TOField.add_le_add h₂ h₃)))
  rw [ff_foil_distinct_labels_unit_gap (label x) (label y) hflip] at hh
  exact TOField.lt_irrefl _ (TOField.lt_of_le_of_lt hh he3)

theorem ff_foil_fixed_symmetry_orbit {X : Type} (T J : X → X) (x : X)
    (hc : ∀ y, J (T y) = T (J y)) (hx : J x = x) (n : TreeN) :
    J (UnaryPath.iterate T n x) = UnaryPath.iterate T n x := by
  induction n with
  | nil => exact hx
  | cons c n ih =>
      change J (T (UnaryPath.iterate T n x)) = T (UnaryPath.iterate T n x)
      rw [hc,ih]

theorem ff_foil_fixed_symmetry_no_label {X : Type} (J : X → X) (label : X → Bool)
    (x : X) (hx : J x = x) (he : ∀ y, label (J y) = !(label y)) : False := by
  have h := he x
  rw [hx] at h
  cases hs : label x <;> (try rw [hs] at h) <;> cases h

theorem ff_foil_certified_selection_requires_lpo (select : TreeR K → Bool)
    (hz : ∀ x, select x = false → x = 𝟘)
    (ha : ∀ x, select x = true → TreeR.RApart x 𝟘) : TreeR.LPO := by
  apply TreeR.lpo_of_zeroOrApart (K := K)
  intro x
  cases h : select x with
  | false => exact Or.inl (hz x h)
  | true => exact Or.inr (ha x h)

theorem ff_foil_certified_branch_existence_iff_lpo :
    (∀ x : TreeR K, x = 𝟘 ∨ ∃ y : TreeR K, x*y = 𝟙) ↔ TreeR.LPO := by
  constructor
  · intro h
    apply TreeR.lpo_of_zeroOrApart (K := K)
    intro x
    cases h x with
    | inl hz => exact Or.inl hz
    | inr hi =>
      obtain ⟨y,hy⟩ := hi
      exact Or.inr (TreeR.apart_of_mul_eq_one hy)
  · intro h x
    cases TreeR.zeroOrApart_of_lpo (K := K) h x with
    | inl hz => exact Or.inl hz
    | inr ha => exact Or.inr (TreeR.exists_inv_of_apart ha)

theorem ff_foil_normalized_limit_one_apart (a : TreeR K) (w den : TreeN → TreeR K)
    (hd : ∀ n, 𝟘 < den n) (hw : ∀ n, w n * den n = a*a)
    (hl : TreeR.ConvergesTo w 𝟙) : TreeR.RApart a 𝟘 := by
  obtain ⟨n,hn⟩ := hl (TreeN.succ TreeN.zero)
  let e : TreeR K := TreeR.ofQ (TOField.eps (K := K) (TreeN.succ TreeN.zero))
  have he : e < (𝟙 : TreeR K) := by
    change TreeR.ofQ (TOField.eps (K := K) (TreeN.succ TreeN.zero)) < 𝟙
    rw [← TreeR.ofQ_one]
    apply TreeR.ofQ_lt_ofQ
    have h := TOField.eps_succ_lt (K := K) TreeN.zero
    rw [TOField.eps_zero] at h
    exact h
  have h₁ : (𝟙 : TreeR K) ≤ w n + e := (hn n (TreeN.le_refl n)).2
  have h₂ := TreeR.add_lt_add_right (-e) (TreeR.lt_of_lt_of_le he h₁)
  rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at h₂
  have h₃ := TreeR.mul_pos h₂ (hd n)
  rw [hw n] at h₃
  exact TreeR.apart_of_apart_mul_left (Or.inr h₃)

theorem ff_foil_total_normalized_limit_requires_lpo
    (w den : TreeR K → TreeN → TreeR K)
    (hd : ∀ a n, 𝟘 < den a n) (hw : ∀ a n, w a n * den a n = a*a)
    (ha : ∀ a, TreeR.RApart a 𝟘 → TreeR.ConvergesTo (w a) 𝟙)
    (ht : ∀ a, TreeR.ConvergesTo (w a) 𝟘 ∨ TreeR.ConvergesTo (w a) 𝟙) : TreeR.LPO := by
  apply TreeR.lpo_of_zeroOrApart (K := K)
  intro a
  cases ht a with
  | inl hz =>
      apply Or.inl
      apply TreeR.eq_of_not_apart
      intro hp
      exact TreeR.zero_ne_one (TreeR.limit_unique hz (ha a hp))
  | inr ho => exact Or.inr (ff_foil_normalized_limit_one_apart a (w a) (den a) (hd a) (hw a) ho)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_completion_no_new_values
#print axioms LocalStar.Rootless.ff_foil_fibre_no_selection
#print axioms LocalStar.Rootless.ff_foil_dyadic_step
#print axioms LocalStar.Rootless.ff_foil_dyadic_in_unit
#print axioms LocalStar.Rootless.ff_foil_arbitrarily_fine_label_flip
#print axioms LocalStar.Rootless.ff_foil_no_uniformly_stable_calibrated_label
#print axioms LocalStar.Rootless.ff_foil_certified_selection_requires_lpo
#print axioms LocalStar.Rootless.ff_foil_certified_branch_existence_iff_lpo
#print axioms LocalStar.Rootless.ff_foil_distinct_labels_unit_gap
#print axioms LocalStar.Rootless.ff_foil_no_equicontinuous_sharp_limit
#print axioms LocalStar.Rootless.ff_foil_fixed_symmetry_orbit
#print axioms LocalStar.Rootless.ff_foil_fixed_symmetry_no_label
#print axioms LocalStar.Rootless.ff_foil_normalized_limit_one_apart
#print axioms LocalStar.Rootless.ff_foil_total_normalized_limit_requires_lpo
