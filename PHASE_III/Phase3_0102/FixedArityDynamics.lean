import Phase3_0101.SectorPersistenceObstruction
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorPeriods

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

theorem p3cz_cross_arity_strict (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) :
    TreeN.PathLT a.b d.b := by
  obtain ⟨o,b,f,x,ρ,hlt,ha,hd⟩ := h
  subst a
  subst d
  exact hlt

theorem p3cz_same_arity_not_cross (a d : OmegaHaarAnchorIndex) (h : a.b = d.b) :
    ¬ (R251Cross a d ∨ R251Cross d a) := by
  intro hc
  rcases hc with hc | hc
  · have hh := p3cz_cross_arity_strict a d hc
    rw [h] at hh
    exact TreeN.not_lt_of_le (TreeN.le_refl _) hh
  · have hh := p3cz_cross_arity_strict d a hc
    rw [h] at hh
    exact TreeN.not_lt_of_le (TreeN.le_refl _) hh

theorem p3cz_same_arity_period_two (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : a.b = d.b) : R251Period p a d (TreeN.succ TreeN.one) :=
  (r251_square_iff_not_cross p a d).mpr (p3cz_same_arity_not_cross a d h)

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "F" => r181ResponseEval p

theorem p3cz_same_arity_commute (a d : OmegaHaarAnchorIndex) (h : a.b = d.b) (U : H) :
    P a (P d U) = P d (P a U) := by
  have hh := (r251_commute_iff_not_cross p a d).mpr (p3cz_same_arity_not_cross a d h) U
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mp hh

def p3czArityRegion (b : TreeN) : R185Region := fun a => a.b = b

theorem p3cz_arity_expr_sector_commute (a : OmegaHaarAnchorIndex) (X : R181ResponseExpr)
    (hx : r185RegionExpr (p3czArityRegion a.b) X) (U : H) :
    P a (F X U) = F X (P a U) := by
  induction X generalizing U with
  | unit => rfl
  | sector d =>
    change d.b = a.b at hx
    exact p3cz_same_arity_commute p a d hx.symm U
  | sum X Y ihx ihy =>
    change P a (omegaHaarCompletion_add p (F X U) (F Y U)) =
      omegaHaarCompletion_add p (F X (P a U)) (F Y (P a U))
    rw [omegaHaarCompletion_reminimize_add,ihx hx.1,ihy hx.2]
  | scale r X ih =>
    change P a (omegaHaarCompletion_scale p r (F X U)) = omegaHaarCompletion_scale p r (F X (P a U))
    rw [omegaHaarCompletion_reminimize_scale,ih hx]
  | product X Y ihx ihy =>
    change P a (F X (F Y U)) = F X (F Y (P a U))
    rw [ihx hx.1,ihy hx.2]

theorem p3cz_arity_expr_commute (b : TreeN) (X Y : R181ResponseExpr)
    (hx : r185RegionExpr (p3czArityRegion b) X) (hy : r185RegionExpr (p3czArityRegion b) Y) (U : H) :
    F X (F Y U) = F Y (F X U) := by
  induction X generalizing U with
  | unit => rfl
  | sector a =>
    change a.b = b at hx
    have hh : r185RegionExpr (p3czArityRegion a.b) Y := by rw [hx]; exact hy
    exact p3cz_arity_expr_sector_commute p a Y hh U
  | sum X Z ihx ihz =>
    change omegaHaarCompletion_add p (F X (F Y U)) (F Z (F Y U)) =
      F Y (omegaHaarCompletion_add p (F X U) (F Z U))
    rw [r181ResponseEval_add,ihx hx.1,ihz hx.2]
  | scale r X ih =>
    change omegaHaarCompletion_scale p r (F X (F Y U)) = F Y (omegaHaarCompletion_scale p r (F X U))
    rw [r181ResponseEval_scale,ih hx]
  | product X Z ihx ihz =>
    change F X (F Z (F Y U)) = F Y (F X (F Z U))
    rw [ihz hx.2,ihx hx.1]

theorem p3cz_arity_history_preserves_sector (a : OmegaHaarAnchorIndex)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (hL : r186HistoryAllowed (p3czArityRegion a.b) L) (U : H) :
    omegaHaarCompletion_energy p (P a (F (r186HistoryExpr L) U)) =
      omegaHaarCompletion_energy p (P a U) := by
  rw [p3cz_arity_expr_sector_commute p a _ (r186HistoryExpr_local _ L hL),r186History_energy]

theorem p3cz_arity_history_fixed_range (a : OmegaHaarAnchorIndex)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (hL : r186HistoryAllowed (p3czArityRegion a.b) L) (U : H) (hU : P a U = U) :
    P a (F (r186HistoryExpr L) U) = F (r186HistoryExpr L) U := by
  rw [p3cz_arity_expr_sector_commute p a _ (r186HistoryExpr_local _ L hL),hU]

theorem p3cz_binary_region_expr_commute (a : OmegaHaarAnchorIndex) (ha : a.b = TreeN.zero)
    (X Y : R181ResponseExpr) (hx : r185RegionExpr (r185ConeRegion a) X)
    (hy : r185RegionExpr (r185ConeRegion a) Y) (U : H) :
    F X (F Y U) = F Y (F X U) := by
  have hh : ∀ d, r185ConeRegion a d → p3czArityRegion a.b d := by
    intro d hd
    change OmegaHaarAnchorLE d a at hd
    change d.b = a.b
    exact TreeN.le_antisymm hd.1 (by rw [ha]; exact TreeN.zero_le _)
  exact p3cz_arity_expr_commute p a.b X Y
    (r185RegionExpr_mono _ _ hh X hx) (r185RegionExpr_mono _ _ hh Y hy) U

theorem p3cz_binary_region_algebra_commute (a : OmegaHaarAnchorIndex) (ha : a.b = TreeN.zero)
    (A B : R181ResponseAlgebra p) (hA : r185RegionAlgebra p (r185ConeRegion a) A)
    (hB : r185RegionAlgebra p (r185ConeRegion a) B) :
    r181AlgebraMul p A B = r181AlgebraMul p B A := by
  obtain ⟨X,hX,rfl⟩ := hA
  obtain ⟨Y,hY,rfl⟩ := hB
  apply r181AlgebraRep_injective p
  funext U
  rw [r181AlgebraMul_rep,r181AlgebraMul_rep]
  exact p3cz_binary_region_expr_commute p a ha X Y hX hY U

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cz_cross_arity_strict

#print axioms LocalStar.Rootless.p3cz_same_arity_not_cross

#print axioms LocalStar.Rootless.p3cz_same_arity_period_two

#print axioms LocalStar.Rootless.p3cz_same_arity_commute

#print axioms LocalStar.Rootless.p3czArityRegion

#print axioms LocalStar.Rootless.p3cz_arity_expr_sector_commute

#print axioms LocalStar.Rootless.p3cz_arity_expr_commute

#print axioms LocalStar.Rootless.p3cz_arity_history_preserves_sector

#print axioms LocalStar.Rootless.p3cz_arity_history_fixed_range

#print axioms LocalStar.Rootless.p3cz_binary_region_expr_commute
#print axioms LocalStar.Rootless.p3cz_binary_region_algebra_commute
