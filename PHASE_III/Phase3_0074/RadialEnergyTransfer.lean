import Phase3_0073.WiredOptimizer
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "V" => (fun H => omegaRadialVariation root b H (omegaGeometricVariationProfile b))
local notation "C" => r164EdgeCoord p
local notation "E" => omegaHaarCompletion_pair p
local notation "df" => omegaHaarCompletion_difference p

def p3bxRadialVector (H : TreeN) : OmegaHaarNamedEnergyCompletion p :=
  r164EdgeSum p (omegaRadialCarrier root b H) (fun e => TreeR.ofQ (omegaEdgeDrop TreeN.zero (V H) e))

theorem p3bx_radial_vector_coordinate (H : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    C (p3bxRadialVector p root b H) e = TreeR.ofQ (omegaEdgeDrop TreeN.zero (V H) e) := by
  unfold p3bxRadialVector
  cases hm : memB e (omegaRadialCarrier root b H)
  · have he := (memB_false_iff e _).mp hm; rw [r164EdgeSum_coord_out p _ (omegaRadialCarrier_nodup root b H) _ e he,
      omegaRadialVariation_drop_off_carrier root b H _ e he,TreeR.ofQ_zero]
  · exact r164EdgeSum_coord_in p _ (omegaRadialCarrier_nodup root b H) _ e ((memB_iff e _).mp hm)

theorem p3bx_radial_difference_drop (H K : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p
      (df (p3bxRadialVector p root b H) (p3bxRadialVector p root b K))).potential e =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero (fun v => V H v + -V K v) e) := by
  rw [omegaHaarCompletion_difference_pinned,omegaRealEdgeDrop_sub,
      ← r164EdgeCoord_drop p (p3bxRadialVector p root b H) e,
      ← r164EdgeCoord_drop p (p3bxRadialVector p root b K) e,
      p3bx_radial_vector_coordinate,p3bx_radial_vector_coordinate,
      omegaEdgeDrop_sub_potentials,TreeR.ofQ_add,TreeR.ofQ_neg]

theorem p3bx_radial_difference_energy (H K : TreeN) (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p
      (df (p3bxRadialVector p root b H) (p3bxRadialVector p root b K))).potential F =
      TreeR.ofQ (omegaEnergyOn TreeN.zero (fun v => V H v + -V K v) F) := by
  rw [← omegaRealEnergyOn_ofQ]
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_congr
  intro e he
  unfold omegaRealEdgeCost
  rw [p3bx_radial_difference_drop,omegaRealEdgeDrop_ofQ]

theorem p3bx_radial_difference_bound (H K : TreeN) (r : QStar)
    (hr : omegaEnergyBound TreeN.zero (fun v => V H v + -V K v) r) :
    let D := df (p3bxRadialVector p root b H) (p3bxRadialVector p root b K)
    E D D ≤ TreeR.ofQ r := by
  dsimp only
  rw [omegaHaarCompletion_pair_self]
  apply (omegaHaarCompletion_energy_exact p _).2
  intro a ha
  obtain ⟨F,hF,rfl⟩ := ha
  rw [p3bx_radial_difference_energy]
  exact TreeR.ofQ_le_ofQ (hr F hF)

theorem p3bx_radial_named_cauchy (μ : TreeN → TreeN) (hμ : OmegaGeneralEnergyCauchy V μ)
    (k H K : TreeN) (hH : TreeN.PathLE (μ k) H) (hK : TreeN.PathLE (μ k) K) :
    let D := df (p3bxRadialVector p root b H) (p3bxRadialVector p root b K)
    E D D ≤ TreeR.ofQ (eps (K := QStar) k) :=
  p3bx_radial_difference_bound p root b H K _ (hμ k H K hH hK)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bxRadialVector
#print axioms LocalStar.Rootless.p3bx_radial_vector_coordinate
#print axioms LocalStar.Rootless.p3bx_radial_difference_drop
#print axioms LocalStar.Rootless.p3bx_radial_difference_energy
#print axioms LocalStar.Rootless.p3bx_radial_difference_bound
#print axioms LocalStar.Rootless.p3bx_radial_named_cauchy
