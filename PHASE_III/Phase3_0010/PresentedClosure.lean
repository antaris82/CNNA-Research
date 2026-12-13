import Phase3_0006.ChainHilbert
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G0j40PinnedRealEnergyAlgebra
import Rootless_Global.G0j34StrongGradientEnergyConvergence
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_F0_A0.PrimitiveOmegaCore
import Phase3_0008.PairedAlgebra
import Phase3_0009.ApproximationClosure
import Phase3_0002.Approximation
import Phase3_0002.Independence
import Phase3_0007.ChainCoordinates
import Phase3_0007.PairedSeries
import Phase3_0008.LinearSeries
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0003.LimitGeometry
import Rootless_Global.G548HaarCompletionDiagonal
import Rootless_Global.G598HaarHalfAnglePlane
import Rootless_Global.G0j47StrongEnergyLimitUniqueness
import Rootless_Global.G557HaarCompletionModuleLaws
import Foundation.Algebra
import Rootless_Global.G546HaarTrackedEnergyCompletion
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "E" => omegaHaarCompletion_pair o
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "P" => p3gFiniteProjection o b (x::ρ)
local notation "δ" => r73HaarSqDist o
local notation "Δ" => omegaHaarCompletion_difference o
local notation "ℒ" => p3gBlockLimit o b x ρ

theorem p3j_finite_projection_selfAdjoint (F : List TreeN) : R165SelfAdjoint o (P F) := by
  intro A B
  unfold p3gFiniteProjection
  rw [omegaHaarCompletion_pair_comm o _ B,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_congr
  intro i hi
  rw [omegaHaarCompletion_pair_comm o B (e i),omegaHaarCompletion_pair_comm o A (e i),mul_comm]

theorem p3j_finite_projection_idem (F : List TreeN) (hF : NodupL F) (X : R174Vector o) : P F (P F X) = P F X := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  unfold p3gFiniteProjection
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_congr
  intro i hi
  change E (e i) (P F X) * E Z (e i) = _
  rw [p3g_finite_projection_coefficient o b x ρ F hF X i hi]

theorem p3j_projection_best_bound (F : List TreeN) (hF : NodupL F) (X Y : R174Vector o) : δ X (P F X) ≤ δ X (P F Y) := by
  unfold r73HaarSqDist
  rw [p3b_projection_error_split o (P F) (p3j_finite_projection_selfAdjoint o b x ρ F) (p3j_finite_projection_idem o b x ρ F hF) Y X]
  have hh := TreeR.add_le_add_right (omegaHaarCompletion_energy o (Δ X (P F X))) (omegaHaarCompletion_energy_nonneg o (P F (Δ X Y)))
  rw [zero_add] at hh
  exact hh

theorem p3j_sqdist_triangle_bound (X Y Z : R174Vector o) : δ X Z ≤ omegaRealTwo * δ X Y + omegaRealTwo * δ Y Z := by
  have h : Δ X Z = omegaHaarCompletion_add o (Δ X Y) (Δ Y Z) := by
    apply omegaHaarCompletion_pair_ext o
    intro C
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
    rw [← add_assoc,LocalStar.sub_add_cancel']
  unfold r73HaarSqDist
  rw [h]
  exact p3h_energy_add_bound o _ _

def p3jBlockLimitName (D : P3gBlockData) : OmegaHaarNamedEnergyCauchy o :=
  omegaHaarNamedDiagonal o (p3gBlockNames o b (x::ρ) D) D.modulus (p3g_block_names_cauchy o b x ρ D)

theorem p3j_block_limit_name_class (D : P3gBlockData) : omegaHaarNamedEnergy_class o (p3jBlockLimitName o b x ρ D) = ℒ D := rfl

theorem p3j_presented_limit_prefix (D : TreeN → P3gBlockData) (μ : TreeN → TreeN) (L : R174Vector o)
    (hL : OmegaHaarCompletionConverges o (fun n => ℒ (D n)) L)
    (hμ : ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE (μ k) m → δ (ℒ (D n)) (ℒ (D m)) ≤ TreeR.ofQ (eps (K := QStar) k)) :
    p3iPrefixModulus o b x ρ L (fun k => (D (μ (TreeN.succ (TreeN.succ k)))).modulus (TreeN.succ (TreeN.succ k))) := by
  intro k n hn
  let j := TreeN.succ (TreeN.succ k)
  let Y := ℒ (D (μ j))
  let F := p3gPrefix (p3gTwice n)
  change δ L (P F L) ≤ _
  have h1 : δ L Y ≤ TreeR.ofQ (eps (K := QStar) j) := by
    apply p3c_limit_sqdist_bound o (fun n => ℒ (D n)) L hL (μ j) (μ j)
    intro m hm
    exact hμ j m (μ j) hm (TreeN.le_refl _)
  have h2 : δ Y (P F Y) ≤ TreeR.ofQ (eps (K := QStar) j) := p3i_block_prefix_modulus o b x ρ (D (μ j)) j n hn
  apply TreeR.le_trans (p3j_projection_best_bound o b x ρ F (p3g_prefix_nodup _) L Y)
  apply TreeR.le_trans (p3j_sqdist_triangle_bound o L Y (P F Y))
  rw [← omegaRealFourEps_shift k]
  exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h1) (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h2)

theorem p3j_presented_pair_complete (D : TreeN → P3gBlockData) (μ : TreeN → TreeN)
    (hμ : ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE (μ k) m → δ (ℒ (D n)) (ℒ (D m)) ≤ TreeR.ofQ (eps (K := QStar) k)) :
    ∃ A : P3hPairSpace o b x ρ, OmegaHaarCompletionConverges o (fun n => ℒ (D n)) (p3hPairRealize o b x ρ A) := by
  obtain ⟨L,hL⟩ := omegaHaarCompletion_complete_of_named o (fun n => ℒ (D n)) μ
    ((r73_haarCauchy_iff_sqDist o _ μ).2 hμ) (fun n => p3jBlockLimitName o b x ρ (D n)) (fun n => p3j_block_limit_name_class o b x ρ (D n))
  have hr := p3i_realized_of_prefix_modulus o b x ρ L _ (p3j_presented_limit_prefix o b x ρ D μ L hL hμ)
  obtain ⟨A,hA⟩ := (p3h_pair_realize_image o b x ρ L).2 hr
  refine ⟨A,?_⟩
  rw [hA]
  exact hL

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3j_finite_projection_selfAdjoint
#print axioms LocalStar.Rootless.p3j_finite_projection_idem
#print axioms LocalStar.Rootless.p3j_projection_best_bound
#print axioms LocalStar.Rootless.p3j_sqdist_triangle_bound
#print axioms LocalStar.Rootless.p3jBlockLimitName
#print axioms LocalStar.Rootless.p3j_block_limit_name_class
#print axioms LocalStar.Rootless.p3j_presented_limit_prefix
#print axioms LocalStar.Rootless.p3j_presented_pair_complete
