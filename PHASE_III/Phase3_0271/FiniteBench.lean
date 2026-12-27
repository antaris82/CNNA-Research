import Phase3_0271.ActiveBlocks
import Phase3_0271.CoupledLedger
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperESpace CNNA.PaperECapture
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne

structure Bench (p : N) where
  wire : H p
  used : Bool → List (H p)
  spare : List (Bool → H p)

variable (p : N) (c : Site) (g : FFLateralSite)

def supply : TreeN → List (Bool → H p)
  | [] => []
  | _::r => (fun _ => Ready p g)::supply r

def start (x : H p) (r : TreeN) : Bench p := ⟨x, fun _ => [], supply p g r⟩

def depth : List (H p) → TreeN
  | [] => o
  | _::xs => s (depth xs)

def step (W : H p → H p) (K : F) (z : Bench p) : Bench p :=
  match z.spare with
  | [] => z
  | v::vs =>
    let x := W z.wire
    let next := fun i =>
      let xs := z.used i
      let Y := bank p c i x o (s (depth p xs))
      contact p g K (Y + -((mass p g xs+𝟙)*price)) (v i) :: shift p g xs
    ⟨x,next,vs⟩

def reserves (i : Bool) : List (Bool → H p) → F
  | [] => 𝟘
  | v::vs => E p (v i) + reserves i vs

def armEnergy (z : Bench p) (i : Bool) := cost p (z.used i) + reserves p i z.spare
def energy (z : Bench p) := E p z.wire + (armEnergy p z false + armEnergy p z true)

theorem reserve_cost (i : Bool) (r : TreeN) :
    reserves p i (supply p g r) = num r*(𝟙+𝟙) := by
  induction r with
  | nil => exact (zero_mul _).symm
  | cons d r ih =>
    cases d
    change E p (Ready p g) + reserves p i (supply p g r) = num (s r)*(𝟙+𝟙)
    rw [ready_energy,ih,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,add_comm]

theorem initial_energy (x : H p) (r : TreeN) :
    energy p (start p g x r) = E p x + (num r*(𝟙+𝟙) + num r*(𝟙+𝟙)) := by
  simp only [energy,start,armEnergy,cost,reserve_cost,zero_add]

theorem arm_budget (W : H p → H p) (K : F) (z : Bench p) (i : Bool) :
    armEnergy p (step p c g W K z) i = armEnergy p z i := by
  rcases z with ⟨x,xs,_|⟨v,vs⟩⟩
  · rfl
  · simp only [step,armEnergy,cost,reserves,shift_cost,← omegaHaarCompletion_pair_self,contact_pair]
    rw [add_assoc,add_left_comm]

theorem budget (W : H p → H p) (h : ∀ x, E p (W x) = E p x) (K : F) (z : Bench p) :
    energy p (step p c g W K z) = energy p z := by
  rw [energy,arm_budget,arm_budget]
  rcases z with ⟨x,xs,_|⟨v,vs⟩⟩
  · rfl
  · exact congrArg (fun y => y + (armEnergy p ⟨x,xs,v::vs⟩ false + armEnergy p ⟨x,xs,v::vs⟩ true)) (h x)

theorem depth_walk (P K : F) (Y : TreeN → F) (t : TreeN) :
    depth p (walk p g P K Y t) = t := by
  have hm (xs : List (H p)) : depth p (shift p g xs) = depth p xs := by
    induction xs with
    | nil => rfl
    | cons v xs ih => exact congrArg s ih
  induction t with
  | nil => rfl
  | cons d t ih =>
    cases d
    exact congrArg s ((hm _).trans ih)

def drive (W : H p → H p) (x : H p) (i : Bool) (t : TreeN) :=
  bank p c i (travel W x t) o t

def built (W : H p → H p) (K : F) (x : H p) (t r : TreeN) : Bench p :=
  ⟨travel W x t, fun i => walk p g price K (drive p c W x i) t, supply p g r⟩

theorem realization (W : H p → H p) (K : F) (x : H p) (t r : TreeN) :
    travel (step p c g W K) (start p g x (t+r)) t = built p c g W K x t r := by
  induction t generalizing r with
  | nil => rfl
  | cons d t ih =>
    cases d
    change step p c g W K (travel (step p c g W K) (start p g x (s t+r)) t) = _
    rw [TreeN.succ_add,← TreeN.add_succ,ih]
    simp only [built,step,TreeN.succ,depth_walk]
    rfl

def face (z : Bench p) (i : Bool) :=
  match z.used i with
  | [] => Ready p g
  | v::_ => v

def atRound (W : H p → H p) (K : F) (x : H p) (l : TreeN) (i : Bool) (t : TreeN) :=
  face p g (travel (step p c g W K) (start p g x l) (s t)) i

theorem front (W : H p → H p) (K : F) (x : H p) (i : Bool) {l t : TreeN} (h : L (s t) l) :
    atRound p c g W K x l i t = output p g price K (drive p c W x i) t := by
  obtain ⟨r,hr⟩ := TreeN.exists_of_le h
  rw [atRound,hr,realization]
  rfl

variable {p c} {T R : H p → H p}

theorem closed_budget (hh : Native p c U U T R) (j k : TreeZ) (K : F) (x : H p) (l t : TreeN) :
    energy p (travel (step p c g (recordStep p c T j k) K) (start p g x l) t) =
    E p x + (num l*(𝟙+𝟙) + num l*(𝟙+𝟙)) := by
  induction t with
  | nil => exact initial_energy p g x l
  | cons d t ih =>
    rw [travel,budget]
    · exact ih
    · exact fun y => conduction hh j k y u

end CNNA.PaperEActivation
