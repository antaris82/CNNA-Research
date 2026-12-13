import Rootless_Global.G518HaarSectorTransfer

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b d : TreeN) (root other : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
variable (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
variable (x : Comp (omegaHaarFormNorm _ hq hp))
local notation "y" => omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x
local notation "U" => omegaHaarRealLift b root hq hp z label hl x
local notation "W" => omegaHaarRealLift d other hr hs z label hl y
local notation "E" => omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)
local notation "M" => omegaHaarFormEnergyValue hr hs y

theorem omegaHaarSectorTransfer_sameTrace :
    OmegaRealCylinderTraceOf hr other U (omegaHaarFormEmbed hr hs (omegaHaarFormBalanceProjection hr hs y)) := by
  rw [omegaHaarSectorTransfer_projection_fixed b d root other hq hp hr hs hposr z label hl x]
  exact omegaHaarSectorTransfer_trace b d root other hq hp hr hs hposr z label hl x

theorem omegaHaarSectorTransfer_energy_lower (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    M + omegaRealEnergyOn (fun v => U v + -W v) F ≤ E := by
  have h := omegaHaarRealLift_globalSameTrace_lower d other hr hs hposr z label hl y U
    (omegaHaarSectorTransfer_sameTrace b d root other hq hp hr hs hposr z label hl x) E
    (fun G hG => (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨G,hG,rfl⟩) F hF
  rw [omegaHaarSectorTransfer_projection_fixed b d root other hq hp hr hs hposr z label hl x] at h
  exact h

theorem omegaHaarSectorTransfer_energy_le : M ≤ E := by
  have h := omegaHaarSectorTransfer_energy_lower b d root other hq hp hr hs hposr z label hl x [] (by trivial)
  change M + 𝟘 ≤ E at h
  rw [add_zero] at h
  exact h

theorem omegaHaarSectorTransfer_residual_energy :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => U v + -W v)) (E + -M) := by
  let V := fun v => U v + -W v
  have hn := omegaRealCylinderTrace_same_null hr other U W _
    (omegaHaarSectorTransfer_sameTrace b d root other hq hp hr hs hposr z label hl x)
    (omegaHaarRealLift_trace_projected d other hr hs hposr z label hl y)
  have he : (fun v => W v + V v) = U := by
    funext v
    dsimp only [V]
    rw [← add_assoc,add_comm (W v) (U v),add_assoc,add_neg_cancel,add_zero]
  have h := omegaHaarRealLift_globalNull_recover_energy d other hr hs hposr z label hl y V hn E
    (by rw [he]; exact omegaHaarRealLift_energy_exact b root hq hp z label hl x)
  rw [omegaHaarSectorTransfer_projection_fixed b d root other hq hp hr hs hposr z label hl x] at h
  exact h

theorem omegaHaarSectorTransfer_energy_eq_iff : M = E ↔ U = W := by
  constructor
  · intro h
    apply omegaHaarRealLift_globalSameTrace_unique d other hr hs hposr z label hl y U
      (omegaHaarSectorTransfer_sameTrace b d root other hq hp hr hs hposr z label hl x)
    intro F hF
    rw [omegaHaarSectorTransfer_projection_fixed b d root other hq hp hr hs hposr z label hl x,h]
    exact (omegaHaarRealLift_energy_exact b root hq hp z label hl x).1 _ ⟨F,hF,rfl⟩
  · intro he
    have hU := omegaHaarRealLift_energy_exact b root hq hp z label hl x
    have hW := omegaHaarRealLift_energy_exact_balanced d other hr hs z label hl y
      (omegaHaarSectorTransfer_balanced b d root other hq hp hr hs hposr z label hl x)
    rw [he] at hU
    exact TreeR.le_antisymm (hW.2 _ hU.1) (hU.2 _ hW.1)

end

theorem omegaHaarSectorTransfer_parameters_independent (b d : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z t : TreeZ) (label otherLabel : TreeN) (hl : label ≠ TreeN.zero) (ht : otherLabel ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x =
      omegaHaarSectorTransfer b d root other hq hp hr hs hposr t otherLabel ht x := by
  have h := omegaHaarSectorTransfer_trace b d root other hq hp hr hs hposr z label hl x
  rw [omegaHaarRealLift_constructionParameters_independent b root hq hp hpos z t label otherLabel hl ht x] at h
  apply omegaHaarFormEmbed_injective hr hs
  exact omegaRealCylinderTrace_unique hr other _ _ _ h
    (omegaHaarSectorTransfer_trace b d root other hq hp hr hs hposr t otherLabel ht x)

end Rootless
end LocalStar
