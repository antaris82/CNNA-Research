import Rootless_Global.G523HaarDownwardComposition
import Rootless_Global.G524HaarTransferAdditivity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarSectorReminimize (b e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu)) : Comp (omegaHaarFormNorm _ ht hu) :=
  omegaHaarSectorTransfer b e root root hq hp ht hu hpost z label hl (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x)

theorem omegaHaarSectorReminimize_balanced (b e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu)) :
    omegaHaarFormBalanceProjection ht hu (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x) = omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x :=
  omegaHaarSectorTransfer_projection_fixed b e root root hq hp ht hu hpost z label hl (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x)

theorem omegaHaarSectorReminimize_idempotent (b e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ e))) (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x) = omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x := by
  unfold omegaHaarSectorReminimize
  rw [omegaHaarSectorTransfer_nested_roundtrip b e root hq hp ht hu hpost z label hl (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x) hposq i hi,
    omegaHaarSectorTransfer_projection_fixed e b root root ht hu hq hp hposq z label hl x]

theorem omegaHaarSectorReminimize_energy_le (b e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ e))) (hi : ∀ c, (i c).idx = c.idx) :
    omegaHaarFormEnergyValue ht hu (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x) ≤ omegaHaarFormEnergyValue ht hu (omegaHaarFormBalanceProjection ht hu x) := by
  unfold omegaHaarSectorReminimize
  rw [omegaHaarSectorTransfer_nested_energy b e root hq hp ht hu hpost z label hl (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x) i hi,
    omegaHaarSectorTransfer_projection_fixed e b root root ht hu hq hp hposq z label hl x]
  exact omegaHaarSectorTransfer_energy_le e b root root ht hu hq hp hposq z label hl x

theorem omegaHaarSectorReminimize_nested_small_after_large (b d e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx)
    (j : Child (TreeN.succ (TreeN.succ d)) → Child (TreeN.succ (TreeN.succ e))) (hj : ∀ c, (j c).idx = c.idx) :
    omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl (omegaHaarSectorReminimize d e root hr hs hposr ht hu hpost z label hl x) = omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x := by
  unfold omegaHaarSectorReminimize
  rw [omegaHaarSectorTransfer_nested_comp_up d e b root root hr hs ht hu hpost hq hp hposq z label hl (omegaHaarSectorTransfer e d root root ht hu hr hs hposr z label hl x) j hj,
    omegaHaarSectorTransfer_nested_comp_down e d b root root ht hu hr hs hposr hq hp hposq z label hl x i hi]

theorem omegaHaarSectorReminimize_nested_large_after_small (b d e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx)
    (j : Child (TreeN.succ (TreeN.succ d)) → Child (TreeN.succ (TreeN.succ e))) (hj : ∀ c, (j c).idx = c.idx) :
    omegaHaarSectorReminimize d e root hr hs hposr ht hu hpost z label hl (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x) = omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x := by
  have hij : ∀ c, (j (i c)).idx = c.idx := fun c => (hj (i c)).trans (hi c)
  unfold omegaHaarSectorReminimize
  rw [omegaHaarSectorTransfer_nested_comp_up b e d root root hq hp ht hu hpost hr hs hposr z label hl (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x) (fun c => j (i c)) hij,
    omegaHaarSectorTransfer_nested_comp_up b d e root root hq hp hr hs hposr ht hu hpost z label hl (omegaHaarSectorTransfer e b root root ht hu hq hp hposq z label hl x) i hi]

theorem omegaHaarSectorReminimize_nested_commute (b d e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ ht hu))
    (i : Child (TreeN.succ (TreeN.succ b)) → Child (TreeN.succ (TreeN.succ d))) (hi : ∀ c, (i c).idx = c.idx)
    (j : Child (TreeN.succ (TreeN.succ d)) → Child (TreeN.succ (TreeN.succ e))) (hj : ∀ c, (j c).idx = c.idx) :
    omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl (omegaHaarSectorReminimize d e root hr hs hposr ht hu hpost z label hl x) = omegaHaarSectorReminimize d e root hr hs hposr ht hu hpost z label hl (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x) :=
  (omegaHaarSectorReminimize_nested_small_after_large b d e root hq hp hposq hr hs hposr ht hu hpost z label hl x i hi j hj).trans
    (omegaHaarSectorReminimize_nested_large_after_small b d e root hq hp hposq hr hs hposr ht hu hpost z label hl x i hi j hj).symm

theorem omegaHaarSectorReminimize_add (b e : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hposq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (ht : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)))
    (hu : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (hpost : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ e)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x y : Comp (omegaHaarFormNorm _ ht hu)) :
    omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl (Comp.add x y) = Comp.add (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl x) (omegaHaarSectorReminimize b e root hq hp hposq ht hu hpost z label hl y) := by
  unfold omegaHaarSectorReminimize
  rw [omegaHaarSectorTransfer_add e b root root ht hu hq hp hposq z label hl x y,
    omegaHaarSectorTransfer_add b e root root hq hp ht hu hpost z label hl]


end Rootless
end LocalStar
