import Rootless_Global.G525HaarNestedReminimization
import Rootless_Global.G487HaarRealBilinearCut

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarSectorTransfer_residual_cross (b d : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp)) (t : Comp (omegaHaarFormNorm _ hr hs)) :
    TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero other (TreeN.succ (TreeN.succ d)) n)
      (omegaHaarRealLift d other hr hs z label hl t)
      (fun v => omegaHaarRealLift b root hq hp z label hl x v +
        -omegaHaarRealLift d other hr hs z label hl (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x) v)) 𝟘 := by
  let y := omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x
  let U := omegaHaarRealLift b root hq hp z label hl x
  let W := omegaHaarRealLift d other hr hs z label hl y
  let V := fun v => U v + -W v
  let M := omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) + -omegaHaarFormEnergyValue hr hs y
  have hn := omegaRealCylinderTrace_same_null hr other U W _
    (omegaHaarSectorTransfer_sameTrace b d root other hq hp hr hs hposr z label hl x)
    (omegaHaarRealLift_trace_projected d other hr hs hposr z label hl y)
  have hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M := by
    intro F hF
    exact (omegaHaarSectorTransfer_residual_energy b d root other hq hp hr hs hposr z label hl x).1 _ ⟨F,hF,rfl⟩
  exact omegaHaarRealLift_globalNull_cross d other hr hs hposr z label hl t V M hM hn

theorem omegaHaarSectorTransfer_nested_pair (b d : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x t : Comp (omegaHaarFormNorm _ hq hp))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarFormEnergyPairValue hr hs (omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl x)
      (omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl t) =
      omegaHaarFormEnergyPairValue hq hp (omegaHaarFormBalanceProjection hq hp x) (omegaHaarFormBalanceProjection hq hp t) := by
  rw [← omegaHaarFormEnergyPair_polarize hr hs (omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl x)
    (omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl t),
    ← omegaHaarFormEnergyPair_polarize hq hp (omegaHaarFormBalanceProjection hq hp x) (omegaHaarFormBalanceProjection hq hp t),
    ← omegaHaarSectorTransfer_add b d root root hq hp hr hs hposr z label hl x t,
    omegaHaarSectorTransfer_nested_energy b d root hq hp hr hs hposr z label hl (Comp.add x t) i hi,
    omegaHaarSectorTransfer_nested_energy b d root hq hp hr hs hposr z label hl x i hi,
    omegaHaarSectorTransfer_nested_energy b d root hq hp hr hs hposr z label hl t i hi,
    omegaHaarFormBalanceProjection_add hq hp x t]

theorem omegaHaarSectorReminimize_residual_energy (b e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ e))) (hi : ∀ c, (i c).idx = c.idx) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => omegaHaarRealLift e root ht hu z label hl x v +
      -omegaHaarRealLift e root ht hu z label hl (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x) v))
      (omegaHaarFormEnergyValue ht hu (omegaHaarFormBalanceProjection ht hu x) +
        -omegaHaarFormEnergyValue ht hu (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x)) := by
  unfold omegaHaarSectorReminimize
  rw [omegaHaarSectorTransfer_nested_preservesPotential b e root hq hp ht hu hpost z label hl
      (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x) i hi,
    omegaHaarSectorTransfer_nested_energy b e root hq hp ht hu hpost z label hl
      (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x) i hi,
    omegaHaarSectorTransfer_projection_fixed e b root root ht hu hq hp hposq z label hl x]
  exact omegaHaarSectorTransfer_residual_energy e b root root ht hu hq hp hposq z label hl x

end Rootless
end LocalStar
