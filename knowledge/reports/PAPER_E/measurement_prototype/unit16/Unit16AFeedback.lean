import Unit16AHistory
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

variable (op : Bank p u → Bank p u)

def feedback (f : TreeN → C) : TreeN → State p
  | [] => admitField (Z p)
  | _::t => chain r g op (admitField (routeStep r (f t) (feedback f t).1.1))

def field (f : TreeN → C) (t : TreeN) := (feedback r g op f t).1.1
def entering (f : TreeN → C) (t : TreeN) := routeStep r (f t) (field r g op f t)
def sent (f : TreeN → C) (t : TreeN) := (feedback r g op f (s t)).2

theorem feedback_eq (f : TreeN → C) (t : TreeN) :
    let x := entering r g op f t
    let a := takePair r x
    feedback r g op f (s t) =
       ((withdraw r x,Z p),op (supply p (R p g) a.1 a.2 u 𝟙)) := by
  change stage op (load r g (entering r g op f t)) = _
  rw [load_eq]
  rfl

theorem returned (f : TreeN → C) (t : TreeN) :
    field r g op f (s t) = withdraw r (entering r g op f t) :=
  congrArg (fun w : State p => w.1.1) (feedback_eq r g op f t)

theorem tracked (f : TreeN → C) (t : TreeN) :
    History r (caught r f t) (field r g op f t) := by
  induction t with
  | nil => exact .start _
  | cons h t ih =>
    cases h
    change History r (caught r f (s t)) (field r g op f (s t))
    rw [returned,caught_step]
    exact after_load r (propagated r (f t) ih).1

theorem no_distortion (f : TreeN → C) (t : TreeN) :
    takePair r (entering r g op f t) = takePair r (caught r f (s t)) :=
  (propagated r (f t) (tracked r g op f t)).2

def index (j : TreeN) := distance r true + j + distance r false

theorem pick_index (j : TreeN) : pickup r j = s (index r j) := TreeN.succ_add _ _

theorem forwarded (f : TreeN → C) (j : TreeN) :
    let x := entering r g op f (index r j)
    let w := feedback r g op f (pickup r j)
    w.2 = op (supply p (R p g) (f j).1 (f j).2 u 𝟙) ∧
    w.1.2 = Z p ∧ takePair r w.1.1 = (𝟘,𝟘) ∧ E p w.1.1 + r173RotationNorm (f j) = E p x := by
  dsimp only
  have he := no_distortion r g op f (index r j)
  rw [← pick_index,collected] at he
  rw [pick_index,feedback_eq]
  dsimp only
  rw [he]
  refine ⟨rfl,rfl,empty r _,?_⟩
  rw [← he]
  exact cost r _

theorem forwarded_live {c : Site} (m : CNNA.PaperESource.Machine p c) (k : F)
    (n b j : TreeN) :
    let f := emittedPair m g k r n b
    (feedback r r.g op f (pickup r j)).2 = op (supply p (R p r.g) (f j).1 (f j).2 u 𝟙) :=
  (forwarded r r.g op (emittedPair m g k r n b) j).1

end CNNA.PaperEUnit.Arrival
