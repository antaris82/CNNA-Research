import Rootless_Global.G477HaarRealLiftHarmonicity
import Rootless_Global.G418SectorPrimitiveEnergyInclusion
import Rootless_Global.G380ClosedVariationProbeGap

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealSectorEnergy_embedding (root : OmegaNode TreeN.zero)
    (q r n : TreeN) (i : Child q → Child r) (hi : ∀ c, (i c).idx = c.idx)
    (U : OmegaNode TreeN.zero → TreeR QStar) :
    omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n) ≤
      omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root r n) :=
  omegaRealEnergyOn_cover_le U _ _ (omegaSectorEdgeCut_nodup _ _ _ _) (omegaSectorEdgeCut_nodup _ _ _ _)
    (fun e he => omegaSectorEdgeCut_embedding TreeN.zero root q r n i hi e he)

theorem omegaRealSectorEnergy_succ (root : OmegaNode TreeN.zero) (q n : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) :
    omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root q n) ≤
      omegaRealEnergyOn U (omegaSectorEdgeCut TreeN.zero root (TreeN.succ q) n) :=
  omegaRealSectorEnergy_embedding root q (TreeN.succ q) n ArityEmbedding.letterSucc (fun _ => rfl) U

theorem omegaHaarRealLift_shared_edge_obstruction (b d : TreeN) (root v : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp)) (y : Comp (omegaHaarFormNorm _ hr hs))
    (c : TreeN) (hc : ¬ TreeN.PathLT c (TreeN.succ (TreeN.succ b)))
    (hneq : omegaHaarRealLift d root hr hs z label hl y (omegaStep TreeN.zero v c) ≠
      omegaHaarRealLift d root hr hs z label hl y v) :
    omegaHaarRealLift b root hq hp z label hl x ≠ omegaHaarRealLift d root hr hs z label hl y := by
  intro he
  apply hneq
  have hh := omegaHaarRealLift_side_constant b root v hq hp z label hl x c hc
  rw [he] at hh
  exact hh

end Rootless
end LocalStar
