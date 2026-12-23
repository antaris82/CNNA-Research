import Unit15TLive
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.OmegaCellTreeN
open LocalStar.Rootless.PortBridge CNNA.PaperFNativeSampling
namespace CNNA.PaperEUnit.Transport

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "minus" => omegaHaarCompletion_difference
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "two" => TreeN.two
local notation "X" => r179ComplexScale
local notation "ca" => ffRecordSelfAmplitude apparatus u
local notation "a" => ca*ca*ca
local notation "b" => -ca
local notation "d" => r84C_sqrtR (𝟙 + -weight)

set_option maxHeartbeats 620000
set_option maxRecDepth 8192
variable {p : N} (c : Site) (r : Setup p)

variable {c}
open CNNA.PaperESource (Machine)
open CNNA.PaperELink (extra shiftOnce)
open CNNA.PaperEPilot (tick)
open CNNA.PaperEFront (travel)

variable (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n j : TreeN)

def move (y : H p) (k : TreeN) (rail : LiftRail p) : LiftRail p
  | [] => y
  | _::i => if TreeN.PathLE (s i) k then rail i else Z p

def patched (x : Apparatus p) : Apparatus p :=
    let z := gate c r (front m g K r j x)
    ⟨shiftOnce (fun w => ((tick m g K w).1,z.src)) (PaperELink.idle p) (extra j) x.driver,
      (move z.early u x.paths.1,move z.late (s (s j)) x.paths.2),
      z.lost,receive r (liftLaunch r j x.paths) x.pair⟩

theorem coincide (x : Apparatus p) (he : cell p r.c (r.T x.spare) r.z = czero) :
    patched m g K r j x = updateAll m g K r j x := by
    dsimp only [patched]
    rw [at_step m g K r j x he]
    have hd :
        shiftOnce (fun w => ((tick m g K w).1,(back (updateAll m g K r j x)).src))
          (PaperELink.idle p) (extra j) x.driver = drained m g K j x.driver := by
        funext i
        cases i <;> rfl
    have hm (v : C) (k : TreeN) (rail : LiftRail p) :
        move (atom p r.c r.z v) k rail = liftRoll r k v rail := by
        funext i
        cases i <;> rfl
    rw [hd]
    dsimp only [back,updateAll,liftEncode]
    change Apparatus.mk _ (move (atom p r.c r.z _) _ _,move (atom p r.c r.z _) _ _) _ _ = _
    rw [hm,hm]

theorem orbit (t : TreeN) :
    travel (patched m g K r j) (prepareAll m g K r n j) t = whole m g K r n j t := by
    induction t with
    | nil => rfl
    | cons h t ih =>
        cases h
        change patched m g K r j (travel _ _ t) = _
        rw [ih,coincide m g K r j _ (spare_empty m g K r n j t)]
        rfl

end CNNA.PaperEUnit.Transport
