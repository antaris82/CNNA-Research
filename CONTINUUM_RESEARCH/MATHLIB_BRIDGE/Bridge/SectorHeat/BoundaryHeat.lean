import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/3a4d73c2faf94b8d9d710aae2346cd22/BoundaryHeat.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.BoundaryHeat.
-- No import line was renamed; all other lines are unchanged.

open scoped BigOperators
open Filter

namespace CNNAComparison

noncomputable section

def boundaryRate (q : ℝ) (n : ℕ) : ℝ := (q-1)*q^n

theorem boundary_rate_nonneg {q : ℝ} (hq : 1 ≤ q) (n : ℕ) : 0 ≤ boundaryRate q n :=
    mul_nonneg (sub_nonneg.mpr hq) (pow_nonneg (by linarith) n)

theorem boundary_rate_succ (q : ℝ) (n : ℕ) : boundaryRate q (n+1) = q*boundaryRate q n := by
    unfold boundaryRate
    rw [pow_succ]
    ring

theorem boundary_rate_mono {q : ℝ} (hq : 1 ≤ q) : Monotone (boundaryRate q) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [boundary_rate_succ]
    nlinarith [boundary_rate_nonneg hq n]

def boundaryHeatFactor (t l : ℝ) : ℝ := Real.exp (-t*l)

theorem boundary_heat_factor_one (l : ℝ) : boundaryHeatFactor 0 l = 1 := by
    unfold boundaryHeatFactor
    rw [neg_zero,zero_mul,Real.exp_zero]

theorem boundary_heat_factor_comp (s t l : ℝ) :
    boundaryHeatFactor (s+t) l = boundaryHeatFactor s l * boundaryHeatFactor t l := by
    unfold boundaryHeatFactor
    rw [show -(s+t)*l=(-s*l)+(-t*l) by ring,Real.exp_add]

theorem boundary_heat_factor_nonneg (t l : ℝ) : 0 ≤ boundaryHeatFactor t l :=
    (Real.exp_pos _).le

theorem boundary_heat_factor_le_one {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) :
    boundaryHeatFactor t l ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hl)

theorem boundary_heat_factor_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (boundaryHeatFactor t) := by
    intro a b hab
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr ht))

theorem boundary_heat_arities_scale (q t : ℝ) (n : ℕ) :
    boundaryHeatFactor t (boundaryRate q (n+1)) =
      boundaryHeatFactor (q*t) (boundaryRate q n) := by
    unfold boundaryHeatFactor
    rw [boundary_rate_succ, show -t * (q * boundaryRate q n) = -(q*t) * boundaryRate q n by ring]

def boundaryHeatCutFactor (q t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => boundaryHeatFactor t (boundaryRate q n)

def boundaryHeatWeight (q t : ℝ) (n : ℕ) : ℝ :=
    boundaryHeatCutFactor q t n - boundaryHeatCutFactor q t (n+1)

theorem boundary_heat_weight_nonneg {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ boundaryHeatWeight q t n := by
    apply sub_nonneg.mpr
    cases n with
    | zero => exact boundary_heat_factor_le_one ht (boundary_rate_nonneg hq 0)
    | succ n => exact boundary_heat_factor_antitone ht (boundary_rate_mono hq (Nat.le_succ n))

theorem boundary_heat_weights_telescope (q t : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, boundaryHeatWeight q t k) + boundaryHeatCutFactor q t n = 1 := by
    induction n with
    | zero => norm_num [boundaryHeatCutFactor]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      change (∑ k ∈ Finset.range n, boundaryHeatWeight q t k) +
        (boundaryHeatCutFactor q t n - boundaryHeatCutFactor q t (n+1)) +
        boundaryHeatCutFactor q t (n+1) = 1
      linarith

theorem boundary_heat_cut_tendsto_zero {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    Tendsto (boundaryHeatCutFactor q t) atTop (nhds 0) := by
    have hg : Tendsto (fun n : ℕ => q^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
    have hpos : 0 < t*(q-1) := mul_pos ht (sub_pos.mpr hq)
    have hrate : Tendsto (fun n : ℕ => (t*(q-1))*q^n) atTop atTop :=
      Tendsto.const_mul_atTop hpos hg
    have hexp : Tendsto (fun n : ℕ => boundaryHeatFactor t (boundaryRate q n)) atTop (nhds 0) := by
      convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hrate using 1
      funext n
      unfold boundaryHeatFactor boundaryRate
      change Real.exp (-(t)*((q-1)*q^n)) = Real.exp (-((t*(q-1))*q^n))
      congr 1
      ring
    exact (tendsto_add_atTop_iff_nat 1).mp hexp

theorem boundary_heat_weights_sum {q t : ℝ} (hq : 1 < q) (ht : 0 < t) :
    HasSum (boundaryHeatWeight q t) 1 := by
    have hs : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, boundaryHeatWeight q t k) atTop (nhds 1) := by
      have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
      have hh := hc.sub (boundary_heat_cut_tendsto_zero hq ht)
      rw [sub_zero] at hh
      refine hh.congr' (Eventually.of_forall (fun n => ?_))
      linarith [boundary_heat_weights_telescope q t n]
    exact (hasSum_iff_tendsto_nat_of_nonneg (boundary_heat_weight_nonneg hq.le ht.le) 1).mpr hs

end

end CNNAComparison
