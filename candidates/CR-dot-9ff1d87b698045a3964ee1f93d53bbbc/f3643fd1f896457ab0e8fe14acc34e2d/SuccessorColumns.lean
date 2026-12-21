import PrimitiveStarParity
import Phase3_0199.GenesisFoilAdjacentTransport
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TreeR
namespace LocalStar.Rootless.SuccessorColumns

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "U" => (fun (p : N) (k : TreeN) (c : Child (r248Arity k)) => r249Eta p k [c])
local notation "V" => (fun (p : N) (k : TreeN) (c : Child (r248Arity k)) =>
    ffFoilAdjacentJ p k c (U p k c))
local notation "Chart" => ffFoilAdjacentChart
local notation "word" => p3exRunCuts
local notation "dist" => r86C_haarDist
local notation "norm" => r85D_energyNorm

private theorem difference_add (p : N) (x y z w : H p) :
    D p (A p x y) (A p z w) = A p (D p x z) (D p y w) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
    rw [neg_add,add_add_add_comm]

theorem two_column_bound (p : N) (k m : TreeN) (c : Child (r248Arity k)) (e : Child (r248Arity m))
    (L : List OmegaHaarAnchorIndex) (x y : F) :
    dist p (word p L (Chart p k c x y))
      (ffFoilAdjacentTransport p k m c e (Chart p k c x y)) ≤
      SComplex.absR x * dist p (word p L (U p k c)) (U p m e) +
      SComplex.absR y * dist p (word p L (V p k c)) (V p m e) := by
    rw [ff_foil_adjacent_transport_chart]
    change norm p (D p (word p L (A p (S p x (U p k c)) (S p y (V p k c))))
        (A p (S p x (U p m e)) (S p y (V p m e)))) ≤ _
    rw [ff_run_add,ff_run_scale,ff_run_scale,difference_add,
        PrimitiveStarParity.scale_difference,PrimitiveStarParity.scale_difference]
    apply TreeR.le_trans (r85D_energyNorm_triangle p _ _)
    rw [r85D_energyNorm_scale,r85D_energyNorm_scale]
    exact TreeR.le_refl _

theorem two_column_unit_box (p : N) (k m : TreeN) (c : Child (r248Arity k)) (e : Child (r248Arity m))
    (L : List OmegaHaarAnchorIndex) (x y ex ey : F) (hx : SComplex.absR x ≤ 𝟙)
    (hy : SComplex.absR y ≤ 𝟙)
    (h₁ : dist p (word p L (U p k c)) (U p m e) ≤ ex)
    (h₂ : dist p (word p L (V p k c)) (V p m e) ≤ ey) :
    dist p (word p L (Chart p k c x y))
      (ffFoilAdjacentTransport p k m c e (Chart p k c x y)) ≤ ex + ey := by
    apply TreeR.le_trans (two_column_bound p k m c e L x y)
    apply TreeR.add_le_add
    · have h := TreeR.mul_le_mul_of_nonneg_left (r86C_haarDist_nonneg p (word p L (U p k c)) (U p m e)) hx
      rw [mul_one,mul_comm] at h
      exact TreeR.le_trans h h₁
    · have h := TreeR.mul_le_mul_of_nonneg_left (r86C_haarDist_nonneg p (word p L (V p k c)) (V p m e)) hy
      rw [mul_one,mul_comm] at h
      exact TreeR.le_trans h h₂


private theorem abs_le_one (x y : F) (h : x*x+y*y ≤ 𝟙) : SComplex.absR x ≤ 𝟙 := by
    apply r67C_le_of_sq_le _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [r85D_absR_square,mul_one]
    apply TreeR.le_trans _ h
    have hh := TreeR.add_le_add_left (x*x) (omegaReal_square_nonneg y)
    rw [add_zero] at hh
    exact hh

theorem two_column_unit (p : N) (k m : TreeN) (c : Child (r248Arity k)) (e : Child (r248Arity m))
    (L : List OmegaHaarAnchorIndex) (x y ex ey : F) (h : x*x+y*y ≤ 𝟙)
    (h₁ : dist p (word p L (U p k c)) (U p m e) ≤ ex)
    (h₂ : dist p (word p L (V p k c)) (V p m e) ≤ ey) :
    dist p (word p L (Chart p k c x y))
      (ffFoilAdjacentTransport p k m c e (Chart p k c x y)) ≤ ex + ey := by
    apply two_column_unit_box p k m c e L x y ex ey (abs_le_one x y h) _ h₁ h₂
    exact abs_le_one y x (by rw [add_comm]; exact h)

end LocalStar.Rootless.SuccessorColumns
