import Rootless_Global.G398LevelHaarForm

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaBalancedChild_last (b : TreeN) (a : Child (TreeN.succ b) → QStar)
    (ha : FinSum.sumC (TreeN.succ b) a = 𝟘) :
    a (Child.last UnitChild.only b) = -FinSum.sumC b (fun c => a (Child.incl UnitChild.only c)) := by
  change FinSum.sumC b (fun i => a (Child.incl UnitChild.only i)) + a (Child.last UnitChild.only b) = 𝟘 at ha
  apply CRing.add_left_cancel (a := FinSum.sumC b (fun c => a (Child.incl UnitChild.only c)))
  rw [ha, add_neg_cancel]

theorem omegaBalancedChild_gram (b : TreeN) (a d : Child (TreeN.succ b) → QStar)
    (ha : FinSum.sumC (TreeN.succ b) a = 𝟘) (hd : FinSum.sumC (TreeN.succ b) d = 𝟘) :
    FinSum.sumC (TreeN.succ b) (fun c => a c * d c) =
      FinSum.sumC b (fun c => a (Child.incl UnitChild.only c) * d (Child.incl UnitChild.only c)) +
      FinSum.sumC b (fun c => a (Child.incl UnitChild.only c)) *
        FinSum.sumC b (fun c => d (Child.incl UnitChild.only c)) := by
  change FinSum.sumC b (fun i => a (Child.incl UnitChild.only i) * d (Child.incl UnitChild.only i)) +
      a (Child.last UnitChild.only b) * d (Child.last UnitChild.only b) = _
  rw [omegaBalancedChild_last b a ha, omegaBalancedChild_last b d hd, neg_mul_neg]

end Rootless
end LocalStar
