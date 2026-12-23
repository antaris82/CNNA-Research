import Rot13Decode
import Rot13Source

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype CNNA.PaperETemporal CNNA.PaperEScreen CNNA.NullScreen
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperERotor

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "V" => R175Coordinates
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => omegaHaarCompletion_pair
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => omegaHaarCompletion_responseIterate
local notation "R" => ffFoilAdjacentNormalizer o

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open CNNA.PaperEPilot CNNA.PaperESource CNNA.PaperESync CNNA.PaperELagCoding
open CNNA.SixArm (Site)
local notation "lt" => TreeN.PathLT

/-- On transverse representatives the existing signed Lorentz action of E34
    and the spectral complex structure on the response port agree. -/
theorem transverse_generator (p : N) (f : R175Frame p) (x : C) :
    r177SignedAction p f r177LorentzSigns r175E34 (r175Embed p f (lift x).val) =
      r175Embed p f (lift (extract p (J p (plane p x)))).val := by
  rw [J_plane,read_plane,r177SignedAction,r175Coords_embed]
  apply congrArg (r175Embed p f)
  apply Cliff.v4_ext <;>
    simp only [Cliff.actG,r175E34,r177LorentzSigns,lift,zero_mul,neg_zero,add_zero,zero_add,
      one_mul,neg_mul,neg_neg]

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q r : C) (n : TreeN)

/-- Compare the two tape heads at accepted ticks. Equality uses both regional
    weights now and the second regional weight one emission later, at any ages. -/
theorem native_decode (hk : ofQ (gain n) ≤ K) (hp : 𝟘 < D q)
    {t b i j : TreeN} (ht : lt t n) (hb : lt b n)
    (hi : Accepted cut i t) (hj : Accepted cut j b) (a d a' d' : TreeN) :
    triple p q i a d = triple p r j a' d' ↔
      signedRay (head m g K q n t) (head m g K r n b) := by
  rw [(pulse_at m g K q n hk ht hi).2,(pulse_at m g K r n hk hb hj).2]
  exact decode hp

/-- The extra raw delays disappear from the conjugation identity when
    indexing by two consecutive accepted ordinals. -/
theorem source_lift (hk : ofQ (gain n) ≤ K) {t b i : TreeN} (ht : lt t n) (hb : lt b n)
    (hi : Accepted cut i t) (hj : Accepted cut (s i) b) :
    sandwich halfTurn (lift (head m g K q n t)).val =
      r175ToHamilton (lift (head m g K q n b)).val := by
  rw [transverse_lift,(pulse_at m g K q n hk ht hi).2,
    (pulse_at m g K q n hk hb hj).2,turn_succ]
  rfl

end CNNA.PaperERotor
