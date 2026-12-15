import Phase3_0098.GreenInformation
import Bridge.RealEvaluation
import Bridge.FiniteIndexPort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
-- CL-76 (claim fbe1a26f021b45ff8649352e07babb90): accepted candidate AdaptiveOptimum.lean, body verbatim; integrated as comparison module Bridge.AdaptiveCut.AdaptiveOptimum.
-- No import line was renamed; all other lines are unchanged.

open scoped BigOperators
open LocalStar.Rootless CNNAComparison.IndexPort

namespace CNNAComparison.AdaptiveOptimum

noncomputable section

def mass (q d : ℕ) : ℝ := ((q : ℝ)^d)⁻¹

private theorem mass_zero (q : ℕ) : mass q 0 = 1 := by
    simp only [mass, pow_zero, inv_one]

private theorem mass_pos {q : ℕ} (hq : 0 < q) (d : ℕ) : 0 < mass q d := by
    unfold mass
    positivity

private theorem mass_succ (q d : ℕ) : mass q (d+1) = mass q d / q := by
    unfold mass
    rw [pow_succ, mul_inv, div_eq_mul_inv]

private theorem mass_anti {q : ℕ} (hq : 1 ≤ q) {i j : ℕ} (h : i ≤ j) :
    mass q j ≤ mass q i := by
    unfold mass
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hq) h)

private theorem adjacent_product {q : ℕ} (hq : 1 ≤ q) (h d : ℕ) :
    0 ≤ (mass q d - mass q h) * (mass q d - mass q (h+1)) := by
    rcases le_or_gt d h with hd | hd
    · exact mul_nonneg (sub_nonneg.mpr (mass_anti hq hd))
        (sub_nonneg.mpr (mass_anti hq (by omega)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mass_anti hq (by omega)))
        (sub_nonpos.mpr (mass_anti hq hd))

def aggregate {b : TreeN} {A : Type} [AddCommMonoid A] (F : ℕ → A) :
    {w : Word (Child b)} → OmegaCylinderDatum b w → A
  | w, .atom _ _ => F w.length
  | _, .split _ sub => ∑ i : Fin (IndexPort.count b), aggregate F (sub (decode i))

def leaves {b : TreeN} {w : Word (Child b)} (T : OmegaCylinderDatum b w) : ℕ :=
    aggregate (fun _ => 1) T

def splits {b : TreeN} : {w : Word (Child b)} → OmegaCylinderDatum b w → ℕ
  | _, .atom _ _ => 0
  | _, .split _ sub => 1 + ∑ i : Fin (IndexPort.count b), splits (sub (decode i))

theorem leaf_budget {b : TreeN} (hb : 1 ≤ IndexPort.count b)
    {w : Word (Child b)} (T : OmegaCylinderDatum b w) :
    leaves T = 1 + (IndexPort.count b - 1) * splits T := by
    induction T with
    | atom w a => rfl
    | split w sub ih =>
        change (∑ i : Fin (IndexPort.count b), leaves (sub (decode i))) =
          1 + (IndexPort.count b - 1) * (1 + ∑ i : Fin (IndexPort.count b), splits (sub (decode i)))
        simp only [ih, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← Finset.mul_sum, mul_add, mul_one, ← add_assoc]
        have h : 1 + (IndexPort.count b - 1) = IndexPort.count b := by omega
        rw [h]
        rfl

theorem kraft {b : TreeN} (hb : 0 < IndexPort.count b)
    {w : Word (Child b)} (T : OmegaCylinderDatum b w) :
    aggregate (mass (IndexPort.count b)) T = mass (IndexPort.count b) w.length := by
    induction T with
    | atom w a => rfl
    | split w sub ih =>
        change (∑ i : Fin (IndexPort.count b), aggregate (mass (IndexPort.count b)) (sub (decode i))) = _
        simp only [ih, List.length_cons, mass_succ, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin]
        have hn : (IndexPort.count b : ℝ) ≠ 0 := by positivity
        field_simp

private theorem affine_identity {b : TreeN} {w : Word (Child b)}
    (T : OmegaCylinderDatum b w) (a c : ℝ) :
    aggregate (fun d => (mass (IndexPort.count b) d - a)*(mass (IndexPort.count b) d - c)) T =
      aggregate (fun d => (mass (IndexPort.count b) d)^2) T
      - (a+c)*aggregate (mass (IndexPort.count b)) T + a*c*(leaves T : ℝ) := by
    induction T with
    | atom w v =>
        change (mass (IndexPort.count b) w.length - a)*(mass (IndexPort.count b) w.length - c) =
          mass (IndexPort.count b) w.length ^ 2 - (a+c)*mass (IndexPort.count b) w.length + a*c*(↑(1:ℕ) : ℝ)
        push_cast
        ring
    | split w sub ih =>
        change (∑ i : Fin (IndexPort.count b), aggregate _ (sub (decode i))) =
          (∑ i : Fin (IndexPort.count b), aggregate _ (sub (decode i))) -
          (a+c)*(∑ i : Fin (IndexPort.count b), aggregate _ (sub (decode i))) +
          a*c*((↑(∑ i : Fin (IndexPort.count b), leaves (sub (decode i)))) : ℝ)
        push_cast
        simp only [ih, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem aggregate_nonneg {b : TreeN} {w : Word (Child b)}
    (T : OmegaCylinderDatum b w) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) : 0 ≤ aggregate f T := by
    induction T with
    | atom w a => exact hf _
    | split w sub ih => exact Finset.sum_nonneg (fun i _ => ih (decode i))

def collision {b : TreeN} {w : Word (Child b)} (T : OmegaCylinderDatum b w) : ℝ :=
    aggregate (fun d => (mass (IndexPort.count b) d)^2) T

theorem affine_lower {b : TreeN} (hb : 1 ≤ IndexPort.count b) (h : ℕ)
    (T : OmegaCylinderDatum b []) :
    mass (IndexPort.count b) h + mass (IndexPort.count b) (h+1) -
      mass (IndexPort.count b) h * mass (IndexPort.count b) (h+1) * (leaves T : ℝ) ≤ collision T := by
    have H := aggregate_nonneg T _ (adjacent_product hb h)
    rw [affine_identity, kraft (by omega : 0 < IndexPort.count b), List.length_nil, mass_zero, mul_one] at H
    unfold collision
    linarith

def alloc (m r i : ℕ) : ℕ := min m (r - i*m)

private theorem sum_alloc_range (m r k : ℕ) :
    (∑ i ∈ Finset.range k, alloc m r i) = min r (k*m) := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_mul, Nat.min_zero]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, Nat.succ_mul]
        unfold alloc
        omega

private theorem sum_alloc (m r q : ℕ) (hr : r ≤ q*m) :
    (∑ i : Fin q, alloc m r i.val) = r := by
    rw [Fin.sum_univ_eq_sum_range, sum_alloc_range, min_eq_left hr]

def balanced (b : TreeN) : (h r : ℕ) → (w : Word (Child b)) → OmegaCylinderDatum b w
  | 0, r, w =>
      if r = 0 then .atom w CSR.zero
      else .split w (fun c => .atom (c::w) CSR.zero)
  | h+1, r, w =>
      .split w (fun c => balanced b h (alloc (IndexPort.count b ^ h) r (encode c).val) (c::w))

theorem balanced_leaves (b : TreeN) (hb : 1 ≤ IndexPort.count b)
    (h r : ℕ) (hr : r ≤ IndexPort.count b ^ h) (w : Word (Child b)) :
    leaves (balanced b h r w) = IndexPort.count b ^ h + (IndexPort.count b - 1)*r := by
    induction h generalizing r w with
    | zero =>
        rw [pow_zero] at hr ⊢
        by_cases h0 : r = 0
        · subst r
          rfl
        · have h1 : r = 1 := by omega
          subst r
          simp only [balanced, ite_eq_right (by decide : (1:ℕ) ≠ 0), leaves, aggregate,
            Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
          change IndexPort.count b = 1 + (IndexPort.count b - 1)
          omega
    | succ h ih =>
        change (∑ i : Fin (IndexPort.count b),
           leaves (balanced b h (alloc (IndexPort.count b^h) r (encode (decode i)).val)
             (decode i :: w))) = _
        simp only [encode_decode]
        have hh : ∀ i : Fin (IndexPort.count b), alloc (IndexPort.count b^h) r i.val ≤ IndexPort.count b^h :=
          fun _ => min_le_left _ _
        simp only [ih _ (hh _), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin]
        rw [← Finset.mul_sum, sum_alloc _ _ _ (by rwa [← pow_succ'])]
        rw [pow_succ']
        rfl

private theorem balanced_annihilate (b : TreeN) (h r : ℕ) (w : Word (Child b))
    (f : ℕ → ℝ) (ha : f (w.length+h) = 0) (hc : f (w.length+h+1) = 0) :
    aggregate f (balanced b h r w) = 0 := by
    induction h generalizing r w with
    | zero =>
        by_cases hr : r = 0
        · simp only [balanced, ite_eq_left hr, aggregate]
          exact ha
        · simp only [balanced, ite_eq_right hr, aggregate, List.length_cons]
          exact Finset.sum_eq_zero (fun _ _ => hc)
    | succ h ih =>
        change (∑ i : Fin (IndexPort.count b), aggregate f
            (balanced b h (alloc (IndexPort.count b^h) r (encode (decode i)).val) (decode i :: w))) = 0
        apply Finset.sum_eq_zero
        intro i _
        apply ih
        · simpa only [List.length_cons, show w.length+1+h = w.length+(h+1) by omega] using ha
        · simpa only [List.length_cons, show w.length+1+h = w.length+(h+1) by omega] using hc

def minimum (q h r : ℕ) : ℝ :=
    mass q h - (r:ℝ)*((q:ℝ)-1)*(mass q h)^2/q

private theorem affine_value {q : ℕ} (hq : 1 ≤ q) (h r : ℕ) :
    mass q h + mass q (h+1) -
      mass q h * mass q (h+1) * (↑(q^h+(q-1)*r):ℝ) = minimum q h r := by
    have q0 : (q:ℝ) ≠ 0 := by positivity
    have p0 : (q:ℝ)^h ≠ 0 := pow_ne_zero _ q0
    rw [mass_succ]
    unfold minimum mass
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one, Nat.cast_pow]
    field_simp
    ring

theorem balanced_optimal (b : TreeN) (hb : 1 ≤ IndexPort.count b) (h r : ℕ)
    (hr : r ≤ IndexPort.count b^h) :
    collision (balanced b h r []) = minimum (IndexPort.count b) h r ∧
      ∀ T : OmegaCylinderDatum b [], leaves T = IndexPort.count b^h+(IndexPort.count b-1)*r →
        minimum (IndexPort.count b) h r ≤ collision T := by
    constructor
    · have H := balanced_annihilate b h r []
          (fun d => (mass (IndexPort.count b) d - mass (IndexPort.count b) h) *
            (mass (IndexPort.count b) d - mass (IndexPort.count b) (h+1)))
          (by simp only [List.length_nil, zero_add, sub_self, zero_mul])
          (by simp only [List.length_nil, zero_add, sub_self, mul_zero])
      rw [affine_identity, kraft (by omega : 0 < IndexPort.count b), List.length_nil, mass_zero,
          mul_one, balanced_leaves b hb h r hr] at H
      rw [← affine_value hb h r]
      unfold collision
      linarith
    · intro T ht
      rw [← affine_value hb h r, ← ht]
      exact affine_lower hb h T

theorem eval_arity (b : TreeN) :
    rationalValue (TField.natCast (K := QStar) b) = (IndexPort.count b : ℝ) := by
    induction b with
    | nil =>
        change rationalValue CSR.zero = (↑(0:ℕ) : ℝ)
        rw [rational_zero, Nat.cast_zero]
    | cons c b ih =>
        rw [TField.natCast_cons, rational_add, rational_one, ih]
        change 1 + (IndexPort.count b : ℝ) = (↑(IndexPort.count b + 1) : ℝ)
        push_cast
        ring

private theorem eval_mass (b : TreeN) (hb : 0 < IndexPort.count b) (w : Word (Child b)) :
    rationalValue (omegaSectorCylinderWeight b (Word.depth w)) = mass (IndexPort.count b) w.length := by
    have hq : (CSR.zero : QStar) < TField.natCast b :=
        (rational_lt _ _).mpr (by rw [rational_zero, eval_arity]; positivity)
    induction w with
    | nil =>
        change rationalValue (TField.inv (CSR.one : QStar)) = mass (IndexPort.count b) 0
        rw [TOField.inv_one, rational_one, mass_zero]
    | cons c w ih =>
        have H := congrArg rationalValue (omegaSectorCylinderWeight_step b hq (Word.depth w))
        rw [rational_mul, eval_arity, ih] at H
        change rationalValue (omegaSectorCylinderWeight b (TreeN.succ (Word.depth w))) =
            mass (IndexPort.count b) (w.length+1)
        rw [mass_succ, eq_div_iff (by positivity : (IndexPort.count b : ℝ) ≠ 0), mul_comm]
        exact H

private theorem eval_sum (b : TreeN) (f : Child b → QStar) :
    rationalValue (FinSum.sumC b f) = ∑ i : Fin (IndexPort.count b), rationalValue (f (decode i)) := by
    induction b with
    | nil =>
        rw [FinSum.sumC_nil, rational_zero]
        exact (Fin.sum_univ_zero _).symm
    | cons c b ih =>
        rw [FinSum.sumC_cons, rational_add, ih]
        change _ = ∑ i : Fin (IndexPort.count b + 1), _
        rw [Fin.sum_univ_castSucc]
        have hl : decode (b := c::b) (Fin.last (IndexPort.count b)) = Child.last c b := by
          rw [← decode_encode (Child.last c b), encode_last]
        rw [hl]
        congr 1

theorem native_collision {b : TreeN} (hb : 0 < IndexPort.count b) {w : Word (Child b)}
    (T : OmegaCylinderDatum b w) : rationalValue (p3crAdaptiveCollision T) = collision T := by
    induction T with
    | atom w a =>
        change rationalValue (p3crCellSquare w) = mass (IndexPort.count b) w.length ^ 2
        rw [p3crCellSquare, rational_mul, eval_mass b hb, pow_two]
    | split w sub ih =>
        change rationalValue (FinSum.sumC b (fun c => p3crAdaptiveCollision (sub c))) =
          ∑ i : Fin (IndexPort.count b), collision (sub (decode i))
        rw [eval_sum]
        exact Finset.sum_congr rfl (fun i _ => ih (decode i))

theorem split_optimum {b : TreeN} (hb : 2 ≤ IndexPort.count b) (h r s : ℕ)
    (hr : r ≤ IndexPort.count b^h) (hs : 1 + (IndexPort.count b-1)*s =
      IndexPort.count b^h+(IndexPort.count b-1)*r) :
    ∃ B : OmegaCylinderDatum b [], splits B = s ∧
      rationalValue (p3crAdaptiveCollision B) = minimum (IndexPort.count b) h r ∧
      ∀ T : OmegaCylinderDatum b [], splits T = s →
        rationalValue (p3crAdaptiveCollision B) ≤ rationalValue (p3crAdaptiveCollision T) := by
    have hq : 1 ≤ IndexPort.count b := by omega
    have hpos : 0 < IndexPort.count b := by omega
    let B := balanced b h r []
    have hB := balanced_leaves b hq h r hr []
    rw [leaf_budget hq, ← hs, Nat.add_left_cancel_iff] at hB
    have hBs : splits B = s := Nat.eq_of_mul_eq_mul_left (by omega) hB
    refine ⟨B,hBs,?_,?_⟩
    · rw [native_collision hpos]
      exact (balanced_optimal b hq h r hr).1
    · intro T ht
      rw [native_collision hpos, native_collision hpos, (balanced_optimal b hq h r hr).1]
      apply (balanced_optimal b hq h r hr).2 T
      rw [leaf_budget hq, ht, hs]

theorem conditional_hs_optimal {b : TreeN} (hb : 2 ≤ IndexPort.count b)
    (E : OmegaCylinderDatum b [] → ℝ)
    (hE : ∀ T, E T = (IndexPort.count b : ℝ) / ((IndexPort.count b : ℝ)-1)^2 *
      rationalValue (p3crAdaptiveCollision T))
    (h r s : ℕ) (hr : r ≤ IndexPort.count b^h)
    (hs : 1 + (IndexPort.count b-1)*s = IndexPort.count b^h+(IndexPort.count b-1)*r) :
    ∃ B : OmegaCylinderDatum b [], splits B = s ∧
      E B = (IndexPort.count b : ℝ) / ((IndexPort.count b : ℝ)-1)^2 *
        minimum (IndexPort.count b) h r ∧
      ∀ T : OmegaCylinderDatum b [], splits T = s → E B ≤ E T := by
    obtain ⟨B,hB,hmin,hopt⟩ := split_optimum hb h r s hr hs
    refine ⟨B,hB,?_,?_⟩
    · rw [hE, hmin]
    · intro T ht
      rw [hE B, hE T]
      exact mul_le_mul_of_nonneg_left (hopt T ht) (by positivity)

def fullSplits (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => fullSplits q h + q^h

theorem band_exists {q : ℕ} (hq : 0 < q) (s : ℕ) :
    ∃ h r : ℕ, r < q^h ∧ s = fullSplits q h + r := by
    induction s with
    | zero => exact ⟨0,0,by simp only [pow_zero, Nat.zero_lt_one],rfl⟩
    | succ s ih =>
        obtain ⟨h,r,hr,hs⟩ := ih
        by_cases H : r+1 = q^h
        · exact ⟨h+1,0,by positivity,by rw [fullSplits]; omega⟩
        · exact ⟨h,r+1,by omega,by omega⟩

theorem full_splits_leaves {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    1 + (q-1)*fullSplits q h = q^h := by
    induction h with
    | zero => rfl
    | succ h ih =>
        rw [fullSplits, mul_add, ← add_assoc, ih, pow_succ']
        calc
          _ = (q-1+1) * q^h := by rw [add_mul, one_mul, add_comm]
          _ = _ := by rw [Nat.sub_add_cancel hq]

theorem budget_band_optimum {b : TreeN} (hb : 2 ≤ IndexPort.count b) (s : ℕ) :
    ∃ h r : ℕ, r < IndexPort.count b^h ∧ s = fullSplits (IndexPort.count b) h + r ∧
      ∃ B : OmegaCylinderDatum b [], splits B = s ∧
        rationalValue (p3crAdaptiveCollision B) = minimum (IndexPort.count b) h r ∧
        ∀ T : OmegaCylinderDatum b [], splits T = s →
          rationalValue (p3crAdaptiveCollision B) ≤ rationalValue (p3crAdaptiveCollision T) := by
    obtain ⟨h,r,hr,hs⟩ := band_exists (by omega : 0 < IndexPort.count b) s
    refine ⟨h,r,hr,hs, split_optimum hb h r s hr.le ?_⟩
    rw [hs, mul_add, ← add_assoc, full_splits_leaves (by omega : 1 ≤ IndexPort.count b)]

theorem green_gain_max {b : TreeN} (hb : 2 ≤ IndexPort.count b) (s : ℕ) :
    let hq : (CSR.zero : QStar) < TField.natCast b :=
      (rational_lt _ _).mpr (by rw [rational_zero, eval_arity]; positivity)
    ∃ B : OmegaCylinderDatum b [], splits B = s ∧
      ∀ T : OmegaCylinderDatum b [], splits T = s →
        rationalValue (p3crAdaptiveGreenGain hq T) ≤ rationalValue (p3crAdaptiveGreenGain hq B) := by
    intro hq
    obtain ⟨h,r,hr,hs,B,hB,hmin,hopt⟩ := budget_band_optimum hb s
    refine ⟨B,hB,?_⟩
    intro T ht
    have H := congrArg rationalValue (p3cv_green_root_information hq T)
    have G := congrArg rationalValue (p3cv_green_root_information hq B)
    rw [rational_mul, rational_add, rational_one, rational_neg, eval_arity] at H G
    rw [H,G]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (neg_le_neg (hopt T ht)) _) (by positivity)

#print axioms band_exists
#print axioms full_splits_leaves
#print axioms budget_band_optimum
#print axioms green_gain_max

#print axioms eval_arity
#print axioms native_collision
#print axioms split_optimum
#print axioms conditional_hs_optimal

#print axioms balanced
#print axioms balanced_leaves
#print axioms balanced_optimal

#print axioms leaf_budget
#print axioms kraft
#print axioms affine_lower

end
end CNNAComparison.AdaptiveOptimum
