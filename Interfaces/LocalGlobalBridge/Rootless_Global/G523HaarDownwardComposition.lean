import Rootless_Global.G522NestedNullTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarSectorTransfer_nested_comp_down (b d e : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp))
    (i : Child (TreeN.succ (TreeN.succ e)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarSectorTransfer d e other other hr hs ht hu hpost z label hl (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x) = omegaHaarSectorTransfer b e root other hq hp ht hu hpost z label hl x := by
  let y := omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x
  let U := omegaHaarRealLift b root hq hp z label hl x
  let W := omegaHaarRealLift d other hr hs z label hl y
  let V := fun v => U v + -W v
  let E := omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)
  let M := omegaHaarFormEnergyValue hr hs y
  have hn : OmegaSelectedRealMeanSquareNull other (TreeN.succ (TreeN.succ d)) V :=
    omegaRealCylinderTrace_same_null hr other U W _
      (omegaHaarSectorTransfer_sameTrace b d root other hq hp hr hs hposr z label hl x)
      (omegaHaarRealLift_trace_projected d other hr hs hposr z label hl y)
  have hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ E + -M := by
    intro F hF
    exact (omegaHaarSectorTransfer_residual_energy b d root other hq hp hr hs hposr z label hl x).1 _ ⟨F,hF,rfl⟩
  have he := omegaSelectedRealMeanSquareNull_nested e (TreeN.succ (TreeN.succ d)) other hr hposr i hi V hn (E + -M) hM
  symm
  apply omegaHaarSectorTransfer_eq_of_trace b e root other hq hp ht hu hpost z label hl x
  exact omegaRealCylinderTrace_of_nullDifference ht other W U _
    (omegaHaarSectorTransfer_trace d e other other hr hs ht hu hpost z label hl y) he

end Rootless
end LocalStar
