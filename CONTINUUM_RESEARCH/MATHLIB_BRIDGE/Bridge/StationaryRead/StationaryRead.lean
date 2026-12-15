import Phase3_0186.GenesisDRPFixedReference
import Bridge.RealEvaluation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
-- CL-71 (claim a656bbf9432f423fa0588105eb57c749): accepted candidate StationaryRead.lean, body verbatim; integrated as comparison module Bridge.StationaryRead.StationaryRead.
-- No import line was renamed; all other lines are unchanged.

open scoped RealInnerProductSpace
open LocalStar.Rootless

namespace CNNAComparison.StationaryRead

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem effect_off_diagonal (T : V →ₗ[ℝ] V)
    (hs : ∀ x y, ⟪T x,y⟫ = ⟪T y,x⟫)
    (he : ∀ x, 0 ≤ ⟪T x,x⟫ ∧ ⟪T x,x⟫ ≤ ⟪x,x⟫)
    (u v : V) (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    |⟪T u,v⟫| ≤ 1/2 := by
    have hvu : ⟪v,u⟫ = 0 := (real_inner_comm u v).trans huv
    have hp := he (u+v)
    have hm := he (u-v)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hs v u, hu, hv, huv, hvu] at hp hm
    exact abs_le.mpr ⟨by linarith [hp.1,hm.2],by linarith [hp.2,hm.1]⟩

theorem projection_effect (T : V →ₗ[ℝ] V)
    (hs : ∀ x y, ⟪T x,y⟫ = ⟪T y,x⟫) (hi : ∀ x, T (T x) = T x) (x : V) :
    0 ≤ ⟪T x,x⟫ ∧ ⟪T x,x⟫ ≤ ⟪x,x⟫ := by
    have he : ⟪T x,x⟫ = ⟪T x,T x⟫ := by
      conv_lhs => rw [← hi x]
      exact hs (T x) x
    have hp : 0 ≤ ⟪T x,T x⟫ := real_inner_self_nonneg
    have hn : 0 ≤ ⟪x-T x,x-T x⟫ := real_inner_self_nonneg
    have hm : ⟪x,T x⟫ = ⟪T x,x⟫ := real_inner_comm (T x) x
    simp only [inner_sub_left,inner_sub_right,hm,← he] at hn
    exact ⟨he ▸ hp, by linarith⟩

private theorem abs_difference_add (x y z a b : ℝ)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (hz : |z| ≤ b) :
    |(x-y)+z| ≤ 2*a+b := by
    have hd : |x-y| ≤ |x|+|y| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
    linarith [abs_add_le (x-y) z]

theorem average_bound (x A C N : ℝ) (hN : 0 < N)
    (h : |x| ≤ A+C*Real.sqrt N) :
    |x/N| ≤ A/N+C/Real.sqrt N := by
    have hs := Real.sqrt_pos.2 hN
    rw [abs_div, abs_of_pos hN]
    calc
      |x| /N ≤ (A+C*Real.sqrt N)/N := div_le_div_of_nonneg_right h hN.le
      _ = A/N+C/Real.sqrt N := by
        rw [add_div]
        congr 1
        apply (div_eq_div_iff (ne_of_gt hN) (ne_of_gt hs)).2
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hN.le]

section Native

open CSR CRing TreeR
local notation "Root" => OmegaNode TreeN.zero
local notation "State" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "qv" => realValue
local notation "P" => omegaHaarCompletion_pair
local notation "s" => TreeN.succ
local notation "z" => ffDRPReferenceOrbit
local notation "S" => ffDRPReferenceVectorSum

private theorem nat_eval (n : TreeN) : qv (natR (K := QStar) n) = (count n : ℝ) := by
    induction n with
    | nil =>
      rw [show (TreeR.natR (K := QStar) []) = 𝟘 from rfl, real_zero]
      rw [show count ([] : TreeN) = 0 from rfl, Nat.cast_zero]
    | cons h n ih =>
      cases h
      change qv (natR (s n)) = (count (s n) : ℝ)
      rw [← TreeN.add_one, natR_add, natR_one, real_add, real_one, ih, count_add, show count TreeN.one = 1 from rfl]
      norm_num

private theorem adjacent_gram (p : Root) (g : FFLateralSite) (f j : TreeN) :
    P p (z p g f j) (z p g f (s j)) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,
      show s j = s TreeN.zero+j by rw [TreeN.succ_add,TreeN.zero_add],
      ff_drp_reference_orbit_orthogonal]

private theorem norm_from_pair (x : V) (N : ℝ) (h : ⟪x,x⟫ = N) :
    ‖x‖ = Real.sqrt N := by
    rw [← h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem actual_average (p : Root) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (J : State p → V) (T : V →L[ℝ] V)
    (hJ : ∀ x y, ⟪J x,J y⟫ = qv (P p x y))
    (hT : ∀ x y, qv (q.eval x y) = ⟪T (J x),J y⟫)
    (M : ℝ) (hM : ∀ j, |⟪T (J (z p g f j)),J (z p g f (s j))⟫| ≤ M)
    (r : State p) (hr : ffRecordMixedStep p g f r = r) (a b : R) (j n : TreeN)
    (hn : 0 < count n) :
    let x := fun v k => cnnaMemory_iter p (ffRecordMixedStep p g f) k
      (omegaHaarCompletion_add p (ffDRPHomometricSource p g a v) r)
    let d := ffDRPStationarySum (fun k => q.eval (x b k) (x b k) +
      -q.eval (x (-b) k) (x (-b) k)) j n
    |qv d/(count n : ℝ)| ≤ 8*|qv b*qv a| *M/(count n : ℝ) +
      4*|qv b| *‖T (J r)‖/Real.sqrt (count n : ℝ) := by
    dsimp only
    apply average_bound _ _ _ _ (by exact_mod_cast hn)
    rw [ff_drp_reference_actual_sum p g f q r hr a b j n]
    dsimp only
    simp only [real_add, real_neg, real_mul, hT]
    have htwo : qv omegaRealTwo = 2 := by
      change qv ((𝟙 : R)+𝟙) = _
      rw [real_add,real_one]
      norm_num
    simp only [htwo]
    let m := (count n : ℝ)
    let v := J (S p (z p g f) j n)
    have hv : ‖v‖ = Real.sqrt m := by
      apply norm_from_pair
      rw [hJ, ff_drp_reference_sum_energy, nat_eval]
    have hbd (k : TreeN) :
        |(2*2*(qv b*qv a))*⟪T (J (z p g f k)),J (z p g f (s k))⟫| ≤
          4*|qv b*qv a| *M := by
      rw [abs_mul, abs_mul (2*2 : ℝ)]
      norm_num only [abs_of_pos (show (0:ℝ)<2*2 by norm_num)]
      exact mul_le_mul_of_nonneg_left (hM k) (by positivity)
    have href : |2*2*qv b*⟪T (J r),v⟫| ≤ 4*|qv b| *‖T (J r)‖*Real.sqrt m := by
      rw [abs_mul, abs_mul (2*2 : ℝ)]
      norm_num only [abs_of_pos (show (0:ℝ)<2*2 by norm_num)]
      have hc := abs_real_inner_le_norm (T (J r)) v
      rw [hv] at hc
      simpa only [_root_.mul_assoc] using mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 4*|qv b| by positivity)
    have hh := abs_difference_add _ _ _ _ _ (hbd (n+j)) (hbd j) href
    rw [← sub_eq_add_neg]
    convert hh using 1; ring

theorem bounded_read (p : Root) (g : FFLateralSite) (f : TreeN)
    (J : State p → V) (T : V →L[ℝ] V)
    (hJ : ∀ x y, ⟪J x,J y⟫ = qv (P p x y)) (j : TreeN) :
    |⟪T (J (z p g f j)),J (z p g f (s j))⟫| ≤ ‖T‖ := by
    have hu (k : TreeN) : ‖J (z p g f k)‖ = 1 := by
      rw [norm_from_pair _ 1 (by rw [hJ,ff_drp_reference_orbit_unit,real_one]),Real.sqrt_one]
    calc
      _ ≤ ‖T (J (z p g f j))‖*‖J (z p g f (s j))‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖T‖ := by
        rw [hu, _root_.mul_one]
        simpa only [hu,_root_.mul_one] using T.le_opNorm (J (z p g f j))

theorem effect_read (p : Root) (g : FFLateralSite) (f : TreeN)
    (J : State p → V) (T : V →L[ℝ] V)
    (hJ : ∀ x y, ⟪J x,J y⟫ = qv (P p x y))
    (hs : ∀ x y, ⟪T x,y⟫ = ⟪T y,x⟫)
    (he : ∀ x, 0 ≤ ⟪T x,x⟫ ∧ ⟪T x,x⟫ ≤ ⟪x,x⟫) (j : TreeN) :
    |⟪T (J (z p g f j)),J (z p g f (s j))⟫| ≤ 1/2 := by
    apply effect_off_diagonal T.toLinearMap hs he
    · rw [hJ,ff_drp_reference_orbit_unit,real_one]
    · rw [hJ,ff_drp_reference_orbit_unit,real_one]
    · rw [hJ,adjacent_gram,real_zero]


theorem fixed_constant_pair_zero (p : Root) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (J : State p → V) (T : V →L[ℝ] V)
    (hJ : ∀ x y, ⟪J x,J y⟫ = qv (P p x y))
    (hT : ∀ x y, qv (q.eval x y) = ⟪T (J x),J y⟫)
    (r : State p) (c : ℝ) (hc : ∀ k, qv (q.eval r (z p g f k)) = c) : c = 0 := by
    have hl (j n : TreeN) :
        qv (q.eval r (S p (z p g f) j n)) = (count n : ℝ)*c := by
      induction n generalizing j with
      | nil =>
        change qv (q.eval r (omegaHaarCompletion_zero p)) = (count ([] : TreeN) : ℝ)*c
        rw [← omegaHaarCompletion_scale_zero p r, ff_drp_symmetric_read_scale_right,
          CSR.zero_mul, real_zero, show count ([] : TreeN) = 0 from rfl, Nat.cast_zero, MulZeroClass.zero_mul]
      | cons h n ih =>
        cases h
        rw [ffDRPReferenceVectorSum, ff_drp_symmetric_read_add_right, real_add, hc, ih]
        change c + (count n : ℝ)*c = (count (s n) : ℝ)*c
        rw [← TreeN.add_one, count_add, show count TreeN.one = 1 from rfl]
        norm_num
        ring
    by_contra hn
    have ha : 0 < |c| := abs_pos.mpr hn
    obtain ⟨k,hk⟩ := exists_nat_gt (‖T (J r)‖/|c|+1)
    have hkpos : 0 < (k : ℝ) := by
      have hh : 0 ≤ ‖T (J r)‖/|c| := by positivity
      linarith
    let n := path (k*k)
    let v := J (S p (z p g f) TreeN.zero n)
    have hv : ‖v‖ = (k : ℝ) := by
      have h : ⟪v,v⟫ = (k : ℝ)^2 := by
        dsimp only [v,n]
        rw [hJ,ff_drp_reference_sum_energy,nat_eval,count_path,Nat.cast_mul,pow_two]
      rw [norm_from_pair _ _ h,Real.sqrt_sq hkpos.le]
    have hb := abs_real_inner_le_norm (T (J r)) v
    rw [hv,← hT (r) (S p (z p g f) TreeN.zero n),hl] at hb
    simp only [n,count_path,Nat.cast_mul,abs_mul,abs_of_pos hkpos] at hb
    have hb' : (k : ℝ)*|c| ≤ ‖T (J r)‖ := by
      apply (mul_le_mul_iff_of_pos_left hkpos).mp
      convert hb using 1 <;> ring
    have hf := (div_lt_iff₀ ha).mp (show ‖T (J r)‖/|c| < (k:ℝ) by linarith)
    linarith


theorem stationary_average (p : Root) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (J : State p → V) (T : V →L[ℝ] V)
    (hJ : ∀ x y, ⟪J x,J y⟫ = qv (P p x y))
    (hT : ∀ x y, qv (q.eval x y) = ⟪T (J x),J y⟫)
    (M : ℝ) (hM : ∀ j, |⟪T (J (z p g f j)),J (z p g f (s j))⟫| ≤ M)
    (a b : R) (j n : TreeN) (hn : 0 < count n) :
    |qv (ffDRPStationarySum (ffDRPStationaryDifference p g f q a b) j n) /
      (count n : ℝ)| ≤ 8*|qv b*qv a| * M/(count n : ℝ) := by
    let r := omegaHaarCompletion_zero p
    have hr : ffRecordMixedStep p g f r = r := by
      rw [show r = omegaHaarCompletion_scale p 𝟘 r from
        (omegaHaarCompletion_scale_zero p r).symm]
      unfold ffRecordMixedStep
      rw [show omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out)
        (ffRecordForeign g f) (omegaHaarCompletion_scale p 𝟘 r) =
          omegaHaarCompletion_scale p 𝟘 (omegaHaarCompletion_responseStep p
            (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) r) from
        r247_iter_scale p _ _ TreeN.one r 𝟘, ff_lateral_limit_scale,
        omegaHaarCompletion_scale_zero, omegaHaarCompletion_scale_zero]
    have hzero : J r = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [hJ,omegaHaarCompletion_pair_zero_left,real_zero]
    have h := actual_average p g f q J T hJ hT M hM r hr a b j n hn
    dsimp only at h
    simp only [r, omegaHaarCompletion_add_zero] at h
    rw [show J (omegaHaarCompletion_zero p) = 0 from hzero] at h
    unfold ffDRPStationaryDifference
    dsimp only
    simpa only [map_zero,norm_zero,MulZeroClass.mul_zero,
      zero_div,_root_.add_zero] using h

theorem step_invariant_reference_zero (p : Root) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (J : State p → V) (T : V →L[ℝ] V)
    (hJ : ∀ x y, ⟪J x,J y⟫ = qv (P p x y))
    (hT : ∀ x y, qv (q.eval x y) = ⟪T (J x),J y⟫)
    (r : State p) (hr : ffRecordMixedStep p g f r = r)
    (hq : ∀ y, q.eval (ffRecordMixedStep p g f r) (ffRecordMixedStep p g f y) = q.eval r y)
    (j : TreeN) : qv (q.eval r (z p g f j)) = 0 := by
    have hc (k : TreeN) : qv (q.eval r (z p g f k)) = qv (q.eval r (z p g f TreeN.zero)) := by
      induction k with
      | nil => rfl
      | cons h n ih =>
        cases h
        have hn := hq (z p g f n)
        rw [hr] at hn
        change qv (q.eval r (ffRecordMixedStep p g f (z p g f n))) = _
        rw [hn,ih]
    rw [hc]
    exact fixed_constant_pair_zero p g f q J T hJ hT r _ hc

end Native

#print axioms projection_effect
#print axioms effect_off_diagonal
#print axioms average_bound
#print axioms actual_average
#print axioms bounded_read
#print axioms effect_read
#print axioms fixed_constant_pair_zero
#print axioms stationary_average
#print axioms step_invariant_reference_zero

end
end CNNAComparison.StationaryRead
