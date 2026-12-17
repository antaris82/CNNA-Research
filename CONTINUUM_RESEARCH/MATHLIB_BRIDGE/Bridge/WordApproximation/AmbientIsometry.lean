import Phase3_0196.GenesisDRPWordDistance
import Bridge.RealEvaluation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/18203a69f65f41708fa208fa6ab8cdc8/AmbientIsometry.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.AmbientIsometry.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TreeR LocalStar.Rootless

namespace CNNAComparison.CL72
noncomputable section

abbrev Node := OmegaNode TreeN.zero
abbrev Vec (p : Node) := OmegaHaarNamedEnergyCompletion p
abbrev Sc := TreeR QStar

local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy

def pair (p : Node) (u v : Vec p) : ℝ := realValue (B p u v)

def isometry (p : Node) (U : Vec p → Vec p) : Prop :=
    ∀ x y, pair p (U x) (U y) = pair p x y

theorem pair_comm (p : Node) (u v : Vec p) : pair p u v = pair p v u :=
    congrArg realValue (omegaHaarCompletion_pair_comm p u v)

theorem nonneg_self (p : Node) (u : Vec p) : 0 ≤ pair p u u := by
    unfold pair
    rw [omegaHaarCompletion_pair_self,← real_zero]
    exact (real_le _ _).1 (omegaHaarCompletion_energy_nonneg p u)

theorem eq_zero_of_pair_zero (p : Node) (u : Vec p) (h : pair p u u = 0) : u = Z p := by
    apply (omegaHaarCompletion_pair_definite p u).1
    apply real_injective
    simpa only [pair,real_zero] using h

theorem difference_self (p : Node) (u v : Vec p) :
    pair p (D p u v) (D p u v) = pair p u u + pair p v v - 2*pair p u v := by
    unfold pair
    rw [omegaHaarCompletion_pair_self,ff_wd_difference_energy,← omegaHaarCompletion_pair_self p u,
        ← omegaHaarCompletion_pair_self p v,real_add,real_add,real_neg,real_add]
    ring

private theorem pair_diff_l (p : Node) (u v w : Vec p) :
    pair p (D p u v) w = pair p u w - pair p v w := by
    unfold pair
    rw [omegaHaarCompletion_pair_difference_left,real_add,real_neg,sub_eq_add_neg]

private theorem pair_diff_r (p : Node) (u v w : Vec p) :
    pair p u (D p v w) = pair p u v - pair p u w := by
    unfold pair
    rw [omegaHaarCompletion_pair_difference_right,real_add,real_neg,sub_eq_add_neg]

private theorem pair_scale_l (p : Node) (a : Sc) (u v : Vec p) :
    pair p (S p a u) v = realValue a * pair p u v := by
    unfold pair
    rw [omegaHaarCompletion_pair_scale_left,real_mul]

private theorem pair_scale_r (p : Node) (a : Sc) (u v : Vec p) :
    pair p u (S p a v) = realValue a * pair p u v := by
    unfold pair
    rw [omegaHaarCompletion_pair_scale_right,real_mul]

def house (p : Node) (d x : Vec p) : Vec p :=
    D p x (S p (realInput (2 * pair p d x / pair p d d)) d)

theorem house_pair (p : Node) (d : Vec p) : isometry p (house p d) := by
    intro x y
    by_cases h : pair p d d = 0
    · have hd := eq_zero_of_pair_zero p d h
      rw [hd]
      unfold house
      simp only [omegaHaarCompletion_scale_zeroVector]
      have hzero (z : Vec p) : D p z (Z p) = z := by
          apply omegaHaarCompletion_pair_ext p
          intro w
          rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
              CRing.neg_zero,CSR.add_zero]
      rw [hzero,hzero]
    · unfold house
      rw [pair_diff_l,pair_diff_r,pair_diff_r,pair_scale_l,pair_scale_r,pair_scale_r,pair_scale_l]
      rw [realInput_spec,realInput_spec,pair_comm p x d]
      field_simp [h]
      ring

theorem house_fix (p : Node) (d z : Vec p) (h : pair p d z = 0) : house p d z = z := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold house
    have hh : realInput (2 * pair p d z / pair p d d) = 𝟘 := by
        apply real_injective
        rw [realInput_spec,h,MulZeroClass.mul_zero,zero_div,real_zero]
    rw [hh,omegaHaarCompletion_scale_zero,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_zero_right,CRing.neg_zero,CSR.add_zero]

theorem house_send (p : Node) (u v : Vec p) (h : pair p u u = pair p v v) :
    house p (D p u v) u = v := by
    by_cases hd : pair p (D p u v) (D p u v) = 0
    · have he := (omegaHaarCompletion_difference_zero_iff p u v).1 (eq_zero_of_pair_zero p _ hd)
      have hh : pair p (D p u v) u = 0 := by
          rw [he,pair_diff_l,_root_.sub_self]
      rw [house_fix _ _ _ hh,he]
    · have hgain : realInput (2 * pair p (D p u v) u / pair p (D p u v) (D p u v)) = 𝟙 := by
          apply real_injective
          rw [realInput_spec,real_one]
          apply (div_eq_iff hd).2
          rw [pair_diff_l,difference_self,pair_comm p v u]
          linarith
      unfold house
      rw [hgain,omegaHaarCompletion_scale_one]
      apply omegaHaarCompletion_pair_ext p
      intro w
      apply real_injective
      change pair p w (D p u (D p u v)) = pair p w v
      rw [pair_diff_r,pair_diff_r]
      ring

theorem match_pair (p : Node) (x y u v : Vec p)
    (hx : pair p x x = pair p u u) (hy : pair p y y = pair p v v)
    (hxy : pair p x y = pair p u v) :
    ∃ U : Vec p → Vec p, isometry p U ∧ U x = u ∧ U y = v := by
    let W := house p (D p x u)
    have hW := house_pair p (D p x u)
    have hWu : W x = u := house_send p x u hx
    let T := house p (D p (W y) v)
    have hT := house_pair p (D p (W y) v)
    have hy' : pair p (W y) (W y) = pair p v v := (hW y y).trans hy
    have hTy : T (W y) = v := house_send p _ _ hy'
    have hxy' := hW x y
    change pair p (W x) (W y) = _ at hxy'
    rw [hWu,hxy] at hxy'
    have hTu : T u = u := by
        apply house_fix
        rw [pair_diff_l,pair_comm p (W y) u,pair_comm p v u,hxy',_root_.sub_self]
    exact ⟨fun z => T (W z),fun a b => (hT _ _).trans (hW a b),
        hWu ▸ hTu,hTy⟩

end
end CNNAComparison.CL72

#print axioms CNNAComparison.CL72.house_pair
#print axioms CNNAComparison.CL72.house_send
#print axioms CNNAComparison.CL72.match_pair
#print axioms CNNAComparison.CL72.pair_comm
#print axioms CNNAComparison.CL72.nonneg_self
#print axioms CNNAComparison.CL72.eq_zero_of_pair_zero
#print axioms CNNAComparison.CL72.difference_self
#print axioms CNNAComparison.CL72.house_fix
