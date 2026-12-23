import Unit15TGate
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

def entering (x y : H p) : Ports p := ⟨x,Z p,Z p,y⟩

def spread (x y : H p) : Ports p :=
    let v := tape p c x o
    ⟨withdraw c x,slot r (writePair p v two),slot r (writePair p v (s two)),
      A p y (slot r (remnant v))⟩

theorem empty_output (x y : H p) (h : cell p r.c y r.z = czero) :
    amount c r (entering x y) = tape p c x o := by
    dsimp only [amount,entering]
    rw [read_zero,h]
    simp only [pull,first,second,rest,remnant,exch,czero,r179ComplexScale,mul_zero,
        cneg,cadd,c106Add,neg_zero,add_zero]

theorem on_dark (x y : H p) (h : cell p r.c y r.z = czero) :
    gate c r (entering x y) = spread c r x y := by
    rw [gate,empty_output c r x y h]
    dsimp only [plus,entering,changeBy,spread]
    rw [omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add,(signs p _).1,(signs p _).2]
    rfl

theorem recover (x y : H p) (h : cell p r.c y r.z = czero) :
    gate c r (spread c r x y) = entering x y := by
    rw [← on_dark c r x y h,inverse]

variable {c}
open CNNA.PaperESource (Machine)
open CNNA.PaperELink (extra)
open CNNA.PaperEPilot (tick)

variable (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n j : TreeN)

def front (x : Apparatus p) : Ports p :=
    entering (tick m g K (x.driver (extra j))).2 (r.T x.spare)

def back (x : Apparatus p) : Ports p :=
    ⟨(x.driver o).2,x.paths.1 o,x.paths.2 o,x.spare⟩

theorem at_step (x : Apparatus p) (h : cell p r.c (r.T x.spare) r.z = czero) :
    gate c r (front m g K r j x) = back (updateAll m g K r j x) :=
    on_dark c r _ _ h

local notation "dev" => whole m g K r n j

theorem spare_empty (t : TreeN) : cell p r.c (r.T (dev t).spare) r.z = czero := by
    rw [same_run,PaperELive.embed,factor]
    exact PaperELive.clear r _ t

theorem actual (t : TreeN) :
    gate c r (front m g K r j (dev t)) = back (dev (s t)) :=
    at_step m g K r j _ (spare_empty m g K r n j t)

theorem rewind_actual (t : TreeN) :
    gate c r (back (dev (s t))) = front m g K r j (dev t) := by
    rw [← actual m g K r n j t,inverse]

end CNNA.PaperEUnit.Transport
