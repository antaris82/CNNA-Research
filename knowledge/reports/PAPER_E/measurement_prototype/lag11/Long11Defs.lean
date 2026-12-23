import LagLimits

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
open CNNA.PaperELimit CNNA.PaperFOutletLimit
namespace CNNA.PaperELag.Long

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "p" => D u
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 450000
set_option maxRecDepth 2400

def twice (i : TreeN) := i+i
def five := s (twice TreeN.two)
def twentyFive := twice (twice five)+five
def lag100 := twice (twice twentyFive)
def fortySeven := twice (twice (twice five)) + (five + TreeN.two)
def lag752 := twice (twice (twice (twice fortySeven)))
def gap : F := 𝟙 + -(wide + p)
def other : F := 𝟙 + -(wide + -p)
structure Near (d : F) : Prop where
  pos : 𝟘 < d
  cut : d < p
  dip : d < beta
  far : d < other
  room : 𝟘 < gap

end CNNA.PaperELag.Long
