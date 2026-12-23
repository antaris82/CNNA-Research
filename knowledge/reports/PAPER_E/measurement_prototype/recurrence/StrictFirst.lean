import TinyBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype.ReturnStep
namespace CNNA.PaperEEmpty

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem strict_first {p : TreeN} (hp : TreeN.PathLT o p) :
    𝟘 < 𝟙 + -(z p).1 := by
  have hn : (z p).1 ≠ 𝟙 := by
    cases p with
    | nil => exact False.elim (TreeN.lt_irrefl o hp)
    | cons d n =>
      cases d
      change (z (s n)).1 ≠ 𝟙
      rw [z,phase_power apparatus.out]
      exact cr1aef_no_positive_return o _
  apply (TreeR.pos_iff _).2
  rcases TOField.lt_or_le (phaseOrbit p).1 𝟙 with hl|hu
  · have h := TreeR.ofQ_lt_ofQ hl
    rw [ofQ_one] at h
    exact h
  · have h := TreeR.ofQ_le_ofQ hu
    rw [ofQ_one] at h
    exact False.elim (hn (TreeR.le_antisymm (z_tiny p).1.2 h))

end CNNA.PaperEEmpty
