import LocalGlobalBridge.G34ArbitraryFourLabels
import Rootless_Global.G25SiblingIntrinsicLeafOperator

open CSR CRing TField TOField ListOps FinSum

namespace LocalStar
namespace LocalGlobalBridge

open Rootless PLie

-- The four-leaf block is the restriction of the intrinsic finite-leaf
-- response projection. This does not claim a full-operator isomorphism.

theorem omegaFourChosen_PfullAction_eq_intrinsicProjection
    (v : OmegaNode TreeN.zero) (ι : Child four → TreeN)
    (hinj : ∀ i j, ι i = ι j → i = j)
    (g : OmegaNode TreeN.zero → QStar) (i : Child four) :
    sumC four (fun j : Child four =>
      Pfull (LV.leaf i) (LV.leaf j) *
        g (omegaStep TreeN.zero v (ι j))) =
      omegaSiblingLeafAction v (omegaFourChosenIndices ι) g (ι i) := by
  have hi : InL (ι i) (omegaFourChosenIndices ι) :=
    inL_mapL ι (Child.mem_enum four i)
  calc
    sumC four (fun j : Child four =>
        Pfull (LV.leaf i) (LV.leaf j) *
          g (omegaStep TreeN.zero v (ι j))) =
        -omegaOutFlux TreeN.zero v
          (omegaSiblingMeanPotential v (omegaFourChosenIndices ι) g) (ι i) :=
      (omegaFourChosen_current_eq_PfullLeaf v ι hinj g i).symm
    _ = omegaSiblingLeafAction v (omegaFourChosenIndices ι) g (ι i) :=
      (omegaSiblingLeafAction_eq_primitiveCurrent v (omegaFourChosenIndices ι)
        (omegaFourChosenIndices_nodup ι hinj) g (ι i) hi).symm

theorem omegaFourChosen_PfullAction_Kirchhoff
    (v : OmegaNode TreeN.zero) (ι : Child four → TreeN)
    (hinj : ∀ i j, ι i = ι j → i = j)
    (g : OmegaNode TreeN.zero → QStar) :
    sumC four (fun i : Child four =>
      sumC four (fun j : Child four =>
        Pfull (LV.leaf i) (LV.leaf j) *
          g (omegaStep TreeN.zero v (ι j)))) = 𝟘 := by
  have hh := omegaSiblingLeafAction_sum_zero v
    (omegaFourChosenIndices ι) (omegaFourChosenIndices_nonempty ι) g
  rw [omegaFourChosenSum] at hh
  calc
    sumC four (fun i : Child four =>
      sumC four (fun j : Child four =>
        Pfull (LV.leaf i) (LV.leaf j) *
          g (omegaStep TreeN.zero v (ι j)))) =
        sumC four (fun i => omegaSiblingLeafAction v (omegaFourChosenIndices ι) g (ι i)) := by
      apply sumC_congr
      intro i
      exact omegaFourChosen_PfullAction_eq_intrinsicProjection v ι hinj g i
    _ = 𝟘 := hh

theorem omegaFourChosen_PfullAction_kernel_is_constant
    (v : OmegaNode TreeN.zero) (ι : Child four → TreeN)
    (hinj : ∀ i j, ι i = ι j → i = j)
    (g : OmegaNode TreeN.zero → QStar)
    (hker : ∀ i : Child four,
      sumC four (fun j : Child four =>
        Pfull (LV.leaf i) (LV.leaf j) *
          g (omegaStep TreeN.zero v (ι j))) = 𝟘) :
    ∀ i : Child four,
      g (omegaStep TreeN.zero v (ι i)) =
        omegaSiblingMean v (omegaFourChosenIndices ι) g := by
  have h0 : ∀ c, InL c (omegaFourChosenIndices ι) →
      omegaSiblingLeafAction v (omegaFourChosenIndices ι) g c = 𝟘 := by
    intro c hc
    obtain ⟨i, _, heq⟩ := inL_mapL_inv hc
    rw [heq]
    rw [← omegaFourChosen_PfullAction_eq_intrinsicProjection v ι hinj g i]
    exact hker i
  have hk := omegaSiblingLeafAction_kernel v (omegaFourChosenIndices ι) g h0
  intro i
  exact hk (ι i) (inL_mapL ι (Child.mem_enum four i))

end LocalGlobalBridge
end LocalStar
