import Rootless_Global.G520HaarNestedSectorTransfer

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarSectorTransfer_eq_of_trace (b d : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp))
    (y : Comp (omegaHaarFormNorm _ hr hs))
    (hy : OmegaRealCylinderTraceOf hr other (omegaHaarRealLift b root hq hp z label hl x) (omegaHaarFormEmbed hr hs y)) :
    omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x = y := by
  apply omegaHaarFormEmbed_injective hr hs
  exact omegaRealCylinderTrace_unique hr other _ _ _
    (omegaHaarSectorTransfer_trace b d root other hq hp hr hs hposr z label hl x) hy

theorem omegaHaarSectorTransfer_eq_of_samePotential (b d e : TreeN) (root other dest : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp))
    (y : Comp (omegaHaarFormNorm _ hr hs))
    (he : omegaHaarRealLift b root hq hp z label hl x = omegaHaarRealLift d other hr hs z label hl y) :
    omegaHaarSectorTransfer b e root dest hq hp ht hu hpost z label hl x = omegaHaarSectorTransfer d e other dest hr hs ht hu hpost z label hl y := by
  apply omegaHaarSectorTransfer_eq_of_trace b e root dest hq hp ht hu hpost z label hl x
  rw [he]
  exact omegaHaarSectorTransfer_trace d e other dest hr hs ht hu hpost z label hl y

theorem omegaHaarSectorTransfer_comp_of_preservesPotential (b d e : TreeN) (root other dest : OmegaNode TreeN.zero)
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
    (he : omegaHaarRealLift d other hr hs z label hl (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x) = omegaHaarRealLift b root hq hp z label hl x) :
    omegaHaarSectorTransfer d e other dest hr hs ht hu hpost z label hl (omegaHaarSectorTransfer b d root other hq hp hr hs hposr z label hl x) = omegaHaarSectorTransfer b e root dest hq hp ht hu hpost z label hl x :=
  omegaHaarSectorTransfer_eq_of_samePotential d b e other root dest hr hs hq hp ht hu hpost z label hl _ x he

theorem omegaHaarSectorTransfer_nested_comp_up (b d e : TreeN) (root dest : OmegaNode TreeN.zero)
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
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarSectorTransfer d e root dest hr hs ht hu hpost z label hl (omegaHaarSectorTransfer b d root root hq hp hr hs hposr z label hl x) = omegaHaarSectorTransfer b e root dest hq hp ht hu hpost z label hl x :=
  omegaHaarSectorTransfer_comp_of_preservesPotential b d e root root dest hq hp hr hs hposr ht hu hpost z label hl x
    (omegaHaarSectorTransfer_nested_preservesPotential b d root hq hp hr hs hposr z label hl x i hi)

end Rootless
end LocalStar
