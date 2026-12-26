import Phase3_0265.LongTrigger
import Phase3_0265.TrainMoment

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.LoadedContact
open CNNA.WeakTrain

namespace CNNA.InfiniteBlocks

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero

def blocks (p : N) (c : Site) : TreeN → V p
    | [] => Z p
    | _ :: k => A p (blocks p c k) (packet p c (offset k) k)

end CNNA.InfiniteBlocks
