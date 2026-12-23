import Live14Rails
import Flow14Ledger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
namespace CNNA.PaperELive

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)

local notation "two" => TreeN.two
local notation "D" => r173RotationNorm
local notation "E" => omegaHaarCompletion_energy
local notation "dark" => omegaHaarCompletion_zero

abbrev LiftRail (p : N) := TreeN → H p
abbrev LiftBuffer (p : N) := LiftRail p × LiftRail p

def liftRail (x : Rail) : LiftRail p := fun j => atom p r.c r.z (x j)

def lift (x : Buffer) : LiftBuffer p := (liftRail r x.1,liftRail r x.2)

def liftBlank (p : N) : LiftBuffer p := (fun _ => dark p,fun _ => dark p)

def liftRoll (j : TreeN) (v : C) (x : LiftRail p) : LiftRail p
  | [] => atom p r.c r.z v
  | _::k => if L (s k) j then x k else dark p

def liftEncode (b : TreeN) (v : C) (x : LiftBuffer p) : LiftBuffer p :=
    (liftRoll r u (writePair p v two) x.1,
     liftRoll r (s (s b)) (writePair p v (s two)) x.2)

def liftLaunch (b : TreeN) (x : LiftBuffer p) : C :=
    let v := cell p r.c (x.1 u) r.z
    let w := cell p r.c (x.2 (s (s b))) r.z
    (v.1+w.1,v.2+w.2)

def liftCharge (x : LiftRail p) : TreeN → F
  | [] => E p (x o)
  | _::j => liftCharge x j + E p (x (s j))

def liftWaiting (b : TreeN) (x : LiftBuffer p) :=
    liftCharge x.1 u + liftCharge x.2 (s (s b))

theorem slot_zero : atom p r.c r.z (𝟘,𝟘) = dark p := by
    unfold atom r169Frame
    simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem lift_blank : lift r blank = liftBlank p :=
    Prod.ext (funext fun _ => slot_zero r) (funext fun _ => slot_zero r)

theorem lift_read (x : Rail) (j : TreeN) : cell p r.c (liftRail r x j) r.z = x j :=
    atom_same p r.c r.z (x j)

theorem lift_roll (j : TreeN) (v : C) (x : Rail) :
    liftRoll r j v (liftRail r x) = liftRail r (roll j v x) := by
    funext a
    cases a with
    | nil => rfl
    | cons h a =>
        change (if L (s a) j then atom p r.c r.z (x a) else dark p) =
          atom p r.c r.z (if L (s a) j then x a else (𝟘,𝟘))
        split
        · rfl
        exact (slot_zero r).symm

theorem lift_encode (b : TreeN) (v : C) (x : Buffer) :
    liftEncode r b v (lift r x) = lift r (encode p b v x) :=
    Prod.ext (lift_roll r u _ x.1) (lift_roll r (s (s b)) _ x.2)

theorem lift_launch (b : TreeN) (x : Buffer) :
    liftLaunch r b (lift r x) = launchPair b x := by
    dsimp only [liftLaunch,lift,launchPair]
    rw [lift_read,lift_read]

theorem slot_pair (v w : C) :
    B p (atom p r.c r.z v) (atom p r.c r.z w) = v.1*w.1 + v.2*w.2 := by
    rw [atom,atom,
        r169Frame_pair p _ _ 𝟙 𝟙 (right_self p r.c r.z) (left_self p r.c r.z) (lr p r.c r.z r.z),
        one_mul,one_mul]

theorem slot_energy (v : C) : E p (atom p r.c r.z v) = D v :=
    (omegaHaarCompletion_pair_self p _).symm.trans (slot_pair r v v)

theorem lift_charge (x : Rail) (j : TreeN) : liftCharge (liftRail r x) j = charge x j := by
    induction j with
    | nil => exact slot_energy r _
    | cons h j ih =>
        rw [liftCharge,charge,ih]
        exact congrArg (fun y => charge x j+y) (slot_energy r _)

theorem lift_waiting (b : TreeN) (x : Buffer) :
    liftWaiting b (lift r x) = waiting b x := by
    dsimp only [liftWaiting,lift,waiting]
    rw [lift_charge,lift_charge]

end CNNA.PaperELive
