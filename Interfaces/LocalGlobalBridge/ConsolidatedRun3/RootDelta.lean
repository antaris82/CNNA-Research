import LocalStar.DeltaEnergyWitnesses
import LocalStar.L2Match

open CSR CRing TField TOField FinSum TreeR

namespace LocalStar.Run3
open LocalStar.Energy

theorem rootDelta_pair_energy (b : TreeN) :
    let u := ballPot b TreeN.zero
    let z := Energy.embed (l2Form b) u
    cnorm2 z = ofQ (𝟙 : QStar) ∧ l2Energy z = ofQ (natCast (K := QStar) b) := by
  dsimp only
  constructor
  · unfold cnorm2
    rw [cpair_embed]
    exact congrArg (fun q : QStar => ofQ q) (DeltaEnergyWitnesses.delta_pair b)
  · unfold l2Energy
    rw [l2EPair_embed]
    exact congrArg (fun q : QStar => ofQ q) (DeltaEnergyWitnesses.delta_energy b)

end LocalStar.Run3

#check @LocalStar.Run3.rootDelta_pair_energy
#print axioms LocalStar.Run3.rootDelta_pair_energy
