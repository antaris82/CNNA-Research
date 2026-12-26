import Phase3_0265.SiblingSilence

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)

namespace CNNA.Radiative.SiblingCapture

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
variable (p : N) (c : Site) (b : TreeN)
local notation "gR" => ffDRPSiblingSideSite c.g.first.node

def previous (x : V p) := Radiative.retreat p c b (write p c (ffLateralLimit p gR true x))

theorem reversible (x : V p) : previous p c b (next p c b x) = x ∧ next p c b (previous p c b x) = x := by
    constructor
    · unfold previous next
      have hi : ffLateralLimit p gR true (ffLateralLimit p gR false (write p c (Radiative.step p c b x))) = write p c (Radiative.step p c b x) :=
          ff_lateral_limit_inverse p gR false _
      rw [hi,write_inverse]
      exact (Radiative.reversible p c b x).1
    · unfold previous next
      rw [(Radiative.reversible p c b _).2,write_inverse]
      exact ff_lateral_limit_inverse p gR true x

end CNNA.Radiative.SiblingCapture
