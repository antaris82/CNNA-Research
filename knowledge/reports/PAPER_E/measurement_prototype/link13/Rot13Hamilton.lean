import Rot13Lift
import Phase3_0126.MarkedAlgebras
import Phase3_0137.ZornQuaternion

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

local notation "Q" => p3ea_complexH
local notation "h" => Quat.hmulS (𝟙 : F)
local notation "Z" => Zorn.p3epEmbed
local notation "E" => r175ToHamilton

/-- Only the axial unit quaternion subgroup. No choice of lift for a general boost. -/
def sandwich (w : C) (v : V) := h (h (Q w) (E v)) (Quat.conjH (Q w))

private theorem polynomial (w : C) (v : V) :
    sandwich w v = (⟨D w*v.y1,D w*v.y2,(across (M w w) v).y3,
      (across (M w w) v).y4⟩ : Quat.H4 F) := by
  let a := PE.var o
  let b := PE.var u
  let X := Quat.symH TreeN.two
  let d := a*a+b*b
  let c := a*a + -(b*b)
  let t := b*a+a*b
  let B0 : Quat.H4 PE := ⟨a,b,PE.zero,PE.zero⟩
  let f := Quat.hmulS PE.one
  exact Quat.eqH_of_check (lookup [w.1,w.2,v.y1,v.y2,v.y3,v.y4]) (show Quat.checkH
    (f (f B0 X) (Quat.conjH B0))
    ⟨d*X.a,d*X.x1,c*X.x2 + -(t*X.x3),t*X.x2+c*X.x3⟩ = true from by decide +kernel)

theorem spin_action (w : C) (hw : r173RotationUnit w) (v : V) :
    sandwich w v = E (across (M w w) v) := by
  rw [polynomial,hw,one_mul,one_mul]
  rfl

theorem transverse_lift (v : V) : sandwich halfTurn v = E (rotor.run v) := by
  rw [spin_action _ root_unit,square_root]
  rfl

theorem unique_lift (w : C) (hw : r173RotationUnit w) :
    (∀ v, sandwich w v = E (rotor.run v)) ↔ w = halfTurn ∨ w = (-halfTurn.1,-halfTurn.2) := by
  rw [← square_fibre _ _ hw root_unit,square_root]
  constructor
  · intro he
    have hh := he ⟨𝟘,𝟘,𝟙,𝟘⟩
    rw [spin_action _ hw] at hh
    have e := congrArg (fun x => (x.x2,x.x3)) hh
    change M (M w w) r173RotationOne = M O r173RotationOne at e
    rwa [r173Rotation_mul_one,r173Rotation_mul_one] at e
  intro he v
  rw [spin_action _ hw,he]
  rfl

/-- Stokes coordinates use the previously chosen cyclic order of the spatial axes. -/
theorem recorded_lift (p : N) (q : C) (k n m : TreeN) :
    sandwich O (cycleAxes.inv.run (reading p q k n)) =
      E (cycleAxes.inv.run (reading p q (s k) m)) := by
  rw [spin_action _ rotor_unit,read_step p q k n m]
  rfl

theorem embedded_action (w : C) (hw : r173RotationUnit w) (v : V) :
    Zorn.zmulG (Zorn.zmulG (Z (Q w)) (Z (E v))) (Z (Quat.conjH (Q w))) =
      Z (E (across (M w w) v)) := by
  rw [Zorn.p3ep_embed_mul,Zorn.p3ep_embed_mul]
  exact congrArg Z (spin_action w hw v)

theorem injection (q r : C) : Z (Q q) = Z (Q r) ↔ q = r := by
  constructor
  · intro he
    have hh := Zorn.p3ep_embed_injective he
    exact Prod.ext (congrArg Quat.H4.a hh) (congrArg Quat.H4.x1 hh)
  exact congrArg (fun x => Z (Q x))

theorem embedded_step (q : C) (k : TreeN) :
    Zorn.zmulG (Z (Q O)) (Z (Q (turn q k))) = Z (Q (turn q (s k))) := by
  rw [Zorn.p3ep_embed_mul,← p3ea_complexH_mul,turn_succ]

theorem stored_norm (q : C) : Zorn.normG (Z (Q q)) = D q := by
  rw [Zorn.p3ep_embed_norm]
  simp only [Quat.normH,Zorn.dot3,p3ea_complexH,r173RotationNorm,zero_mul,add_zero]

/-- Compatibility of the lift with the existing left action on a marked Ω frame. -/
theorem frame_step (p : N) (f : R175Frame p) (q : C) (k : TreeN) :
    p3ea_leftH p f (Q O) (p3ea_writeH p f (Q (turn q k))) =
      p3ea_writeH p f (Q (turn q (s k))) := by
  rw [p3ea_leftH,p3ea_read_writeH,← p3ea_complexH_mul,turn_succ]

end CNNA.PaperERotor
