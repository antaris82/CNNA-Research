import Unit16ARecord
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

open CNNA.PaperEFront (travel)
open CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger CNNA.PaperELink
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.PaperEPilot CNNA.PaperEActivation
local notation "num" => (TreeR.natR : TreeN → F)

structure OnlineState (p : N) (d : TreeN) where
  driver : TreeN → Coupled p
  paths : LiftBuffer p
  spare : H p
  wire : H p
  records : List (Bank p d)

variable {c : Site} (m : Machine p c) (k : F) (op : Bank p u → Bank p u)
    (depth : TreeN) (expand : Bank p u → Bank p depth)

def onlineTick (b : TreeN) (x : OnlineState p depth) : OnlineState p depth :=
  let v := PaperELive.output m g k b x.driver
  let row := liftLaunch r b x.paths
  let y := chain r r.g op (admitField (routeStep r row x.wire))
  ⟨drained m g k b x.driver,liftEncode r b v x.paths,PaperELive.inject r x.spare (remnant v),
   y.1.1,expand y.2 :: x.records⟩

def onlineStart (n : TreeN) : OnlineState p depth :=
  ⟨PaperELink.single (PaperELink.idle p) (PaperEPilot.system m g k ideal n o) o,liftBlank p,
   Z p,Z p,[]⟩

def online (n b : TreeN) :=
  travel (onlineTick r g m k op depth expand b) (onlineStart g m k depth n)

def onlineLift (x : Coupling p) : OnlineState p depth :=
  ⟨x.driver,x.paths,x.spare,x.wire,List.map expand x.records⟩

theorem online_step (b : TreeN) (x : Coupling p) :
    onlineTick r g m k op depth expand b (onlineLift depth expand x) =
      onlineLift depth expand (tick r g m k op b x) := rfl

variable (n b : TreeN)
local notation "trial" => experiment r g m k op n b
local notation "active" => online r g m k op depth expand n b
local notation "generated" => emittedPair m g k r n b

theorem online_eq (t : TreeN) :
    active t = onlineLift depth expand (trial t) := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    cases h
    change onlineTick r g m k op depth expand b (active t) = _
    rw [ih]
    exact online_step r g m k op depth expand b _

theorem online_map (t : TreeN) :
    (active t).records = List.map expand (trial t).records := by
  rw [online_eq]
  rfl

theorem online_recorded (j : TreeN) :
    let a := generated j
    (active (pickup r j)).records =
      expand (op (supply p (R p r.g) a.1 a.2 u 𝟙)) :: (active (index r j)).records := by
  rw [online_map,online_map,recorded]
  rfl

theorem online_signed (t : TreeN) : liftLaunch r b (active t).paths = generated t := by
  rw [online_eq]
  exact signed_row r g m k op n b t

def archiveForm (p : N) (d : TreeN) : List (Bank p d) → List (Bank p d) → F
  | x::xs, y::ys => archiveForm p d xs ys + J*(form p d x y).1
  | _, _ => 𝟘

def onlineInUse {d : TreeN} (b : TreeN) (x : OnlineState p d) :=
  (sumSlots control x.driver (extra b) + slots x.driver (extra b)) +
  (liftWaiting b x.paths + ((E p x.wire + archiveForm p d x.records x.records) + E p x.spare))

theorem diagonal (xs : List (Bank p u)) :
    archiveForm p u xs xs = value (p:=p) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [archiveForm,value,ih]

theorem store_gram (f h : TreeN → C) (t : TreeN) :
    archiveForm p u (store r op f t) (store r op h t) = archive r r.g op f h t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a
    rw [store,store,archiveForm,ih]
    rfl

variable {back : Bank p u → Bank p u} (hi : Iso p u op back)
    (hex : ∀ x y,form p depth (expand x) (expand y) = form p u x y)
    (hk : ofQ (PaperEPilot.gain n) ≤ k)

include hex

theorem online_form (xs ys : List (Bank p u)) :
    archiveForm p depth (List.map expand xs) (List.map expand ys) =
      archiveForm p u xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys => rw [List.map_cons,List.map_cons,archiveForm,archiveForm,hex,ih]

theorem online_usage (t : TreeN) :
    onlineInUse b (active t) = inUse b (trial t) := by
  rw [online_eq]
  dsimp only [onlineLift,onlineInUse,inUse]
  rw [online_form depth expand hex,diagonal]

include hi

theorem online_pair {c' : Site} (m' : Machine p c') (g' : FFLateralSite) (k' : F) (n' b' t : TreeN) :
    let y := online r g' m' k' op depth expand n' b' t
    B p (active t).wire y.wire + archiveForm p depth (active t).records y.records =
      packetPair generated (emittedPair m' g' k' r n' b') t := by
  dsimp only
  rw [online_eq,online_eq,factored,factored]
  dsimp only [onlineLift]
  rw [online_form depth expand hex,store_gram]
  exact ledger r r.g op hi _ _ _

theorem online_all_rows (t : TreeN) :
    let zs := (active (latency r+t)).records
    archiveForm p depth zs zs = packetPair generated generated t := by
  dsimp only
  rw [online_map,online_form depth expand hex,diagonal]
  exact all_rows r g m k op n b hi t

include hk

theorem online_closed (t : TreeN) :
    onlineInUse b (active t) =
       𝟙 + num n * (𝟙+𝟙) + (m.charge*m.charge+num n)*r173RotationNorm ideal := by
  rw [online_usage r g m k op depth expand n b hex]
  exact closed r g m k op n b hi hk t

end CNNA.PaperEUnit.Arrival
