import Rootless_Global.G271SectorShellCurrent
import Rootless_Global.G273RootCylinderCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The conservation statement refers to sums of actual primitive edge
    drops. Every finite selected level has the same oriented flux as level 0. -/
theorem omegaMatchedSide_shell_flux_is_root_flux
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellCurrent b z label hl amplitude n =
      omegaMatchedSideShellCurrent b z label hl amplitude TreeN.zero :=
  omegaMatchedSideShellCurrent_conserved b z label hl amplitude n

/-- Shell energy factors as conserved oriented flux times the oriented
    primitive potential drop at the given depth. This is a finite identity;
    it asserts no unconstructed flux measure on the space of all ends. -/
theorem omegaMatchedSide_shell_power_root_flux
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellEnergy b z label hl amplitude n =
      omegaMatchedSideShellCurrent b z label hl amplitude TreeN.zero *
        omegaSectorLevelDrop b n amplitude := by
  rw [omegaMatchedSideShellEnergy_current_drop,
    omegaMatchedSideShellCurrent_conserved]

/-- For every balanced finite amplitude family the selected origin has
    zero net outgoing current on its selected children. Other primitive
    branches are not silently counted as physical electrodes. -/
theorem omegaBalancedRootCurrent_balanced_certificate
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘) :
    omegaBalancedRootCurrent b z label hl amplitude = 𝟘 :=
  omegaBalancedRootCurrent_zero b z label hl amplitude hbal

end Rootless
end LocalStar
