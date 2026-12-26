import Phase3_0264.ContactTreeN
import Phase3_0250.CL160ReturnBoundary

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode cross_read)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
open CNNA.SixArm (Site)

namespace CNNA.LoadedContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul

variable (p : N) (c : Site) (b : TreeN)

local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "L" => mode p g c.l
local notation "W" => ffLateralIn p h
local notation "J" => ffLateralOut p h o
local notation "T" => round p c.toPorts b
local notation "I" => slot p c.toPorts
local notation "R" => r174AmbientRotation p (L o) (L (s o))

set_option maxHeartbeats 200000
set_option maxRecDepth 4096

theorem same (j : TreeN) : B p (L j) (L j) = 𝟙 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.l).1 j

theorem apart {i j : TreeN} (hij : i ≠ j) : B p (L i) (L j) = 𝟘 :=
    (ff_buffer_arm_gram p c.g.first.node c.g.first.arity c.l).2 i j hij

theorem inlet_orth (i j : TreeN) : B p (W i) (L j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondIn c.l
        (fun e => c.si (congrArg Child.idx e.symm)) i j

theorem slot_orth (j : TreeN) : B p J (L j) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.secondOut c.l
        (fun e => c.so (congrArg Child.idx e.symm)) o j

theorem frame : r170OrthonormalFrame p (L o) (L (s o)) :=
    ⟨same p c _,same p c _,apart p c (by decide +kernel)⟩

theorem stationary (x : V p) (j : TreeN) : B p (L j) (T x) = B p (L j) x := by
    have hu := ff_lateral_other_cut_fixed p g true c.l c.fo c.fi (L j)
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity c.l) (L j) = L j
        from ff_buffer_read_same p c.g.first.node c.g.first.arity c.l j] at hu
    have hx := ff_lateral_limit_pair p g true (L j) x
    rw [hu] at hx
    unfold round PaperFO6Concurrent.run
    exact (cross_read p h c.k c.lo b _ c.l c.so c.si c.sep j).trans
        ((cross_read p g c.k c.ko b _ c.l c.fo c.fi c.sep j).trans hx)

def meter (x : V p) : C := (B p (L o) x,B p (L (s o)) x)
def pilot (x : V p) : F := B p (L (s (s o))) x
def control (x : V p) : F := pilot p c x * I x
def contact (x : V p) := R (turn (control p c x)) x
def step (x : V p) := T (contact p c x)
def orbit (x : V p) (n : TreeN) := UnaryPath.iterate (step p c b) n x
def charge (x : V p) := (meter p c x).1 * (meter p c x).1
def outlet (x : V p) := (meter p c x).2 * (meter p c x).2

theorem untouched (v x : V p) (ha : B p v (L o) = 𝟘) (hb : B p v (L (s o)) = 𝟘)
        (z : C) (hz : r173RotationUnit z) : B p v (R z x) = B p v x := by
    have he := r174AmbientRotation_pair p _ _ v x (frame p c) z hz
    rwa [r174AmbientRotation_fixed_of_orthogonal p _ _ _ z ha hb] at he

theorem control_fixed (x : V p) (z : C) (hz : r173RotationUnit z) :
        control p c (R z x) = control p c x := by
    unfold control pilot slot
    rw [untouched p c _ x (apart p c (by decide +kernel)) (apart p c (by decide +kernel)) z hz,
        untouched p c _ x (slot_orth p c _) (slot_orth p c _) z hz]

def undoContact (x : V p) := R (r173RotationInv (turn (control p c x))) x

theorem contact_inverse (x : V p) :
    undoContact p c (contact p c x) = x ∧ contact p c (undoContact p c x) = x := by
    unfold undoContact contact
    constructor
    · rw [control_fixed p c x _ (turn_unit _),r174AmbientRotation_inverse p _ _ _ (frame p c) _ (turn_unit _)]
    · rw [control_fixed p c x _ (r173Rotation_inv_unit _ (turn_unit _)),
          r174AmbientRotation_comp p _ _ _ (frame p c),r173Rotation_mul_inv _ (turn_unit _),
          r174AmbientRotation_one]

def back (x : V p) := ffLateralLimit p g false
    (ewBridgeOutletInv p g c.k b (ewBridgeOutletInv p h c.k b x))

def retreat (x : V p) := undoContact p c (back p c b x)

theorem reversible (x : V p) :
    retreat p c b (step p c b x) = x ∧ step p c b (retreat p c b x) = x := by
    have h₁ (y : V p) : back p c b (T y) = y := by
        unfold back round PaperFO6Concurrent.run
        rw [cl104_inv_step p h c.k c.lo,cl104_inv_step p g c.k c.ko]
        exact ff_lateral_limit_inverse p g true y
    have h₂ (y : V p) : T (back p c b y) = y := by
        have hl (z : V p) : ffLateralLimit p g true (ffLateralLimit p g false z) = z :=
            ff_lateral_limit_inverse p g false z
        unfold back round PaperFO6Concurrent.run
        rw [hl,cl104_step_inv p g c.k c.ko,cl104_step_inv p h c.k c.lo]
    unfold retreat step
    constructor
    · rw [h₁,(contact_inverse p c x).1]
    · rw [(contact_inverse p c _).2,h₂]

theorem energy (x : V p) : E p (step p c b x) = E p x := by
    unfold step contact
    rw [← omegaHaarCompletion_pair_self,round_pair,
        r174AmbientRotation_pair p _ _ _ _ (frame p c) _ (turn_unit _),omegaHaarCompletion_pair_self]

theorem orbit_succ (x : V p) (n : TreeN) :
    orbit p c b x (s n) = step p c b (orbit p c b x n) := rfl

theorem orbit_energy (x : V p) (n : TreeN) : E p (orbit p c b x n) = E p x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        change E p (orbit p c b x (s n)) = _
        rw [orbit_succ,energy,ih]

theorem read (x : V p) :
    meter p c (step p c b x) = M (turn (control p c x)) (meter p c x) := by
    unfold step meter
    rw [stationary,stationary,omegaHaarCompletion_pair_comm p (L o),
        omegaHaarCompletion_pair_comm p (L (s o)),omegaHaarCompletion_pair_comm p (L o) x,
        omegaHaarCompletion_pair_comm p (L (s o)) x]
    exact r174AmbientRotation_coord p _ _ _ (frame p c) _

theorem transfer (x : V p) :
    charge p c (step p c b x) + outlet p c (step p c b x) = charge p c x + outlet p c x := by
    change r173RotationNorm (meter p c (step p c b x)) = r173RotationNorm (meter p c x)
    rw [read,r173Rotation_norm_mul,show r173RotationNorm (turn (control p c x)) = 𝟙
        from turn_unit _,one_mul]

theorem pilot_orbit (x : V p) (n : TreeN) : pilot p c (orbit p c b x n) = pilot p c x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        change pilot p c (orbit p c b x (s n)) = _
        rw [orbit_succ,← ih]
        unfold pilot step contact
        rw [stationary,untouched p c _ _ (apart p c (by decide +kernel))
            (apart p c (by decide +kernel)) _ (turn_unit _)]

theorem inlet_orbit (x : V p) (n j : TreeN) :
    B p (W j) (orbit p c b x n) = B p (W (j+n)) x := by
    induction n generalizing j with
    | nil =>
        change B p (W j) x = B p (W (j+o)) x
        rw [TreeN.add_zero]
    | cons i n ih =>
        cases i
        change B p (W j) (orbit p c b x (s n)) = B p (W (j+s n)) x
        rw [orbit_succ,step,right_inlet,contact,untouched p c _ _
            (inlet_orth p c _ _) (inlet_orth p c _ _) _ (turn_unit _),
            ih,TreeN.succ_add,TreeN.add_succ]

def feed (x : V p) : TreeN → F
    | [] => I x
    | _ :: n => B p (W n) x

theorem arrival (x : V p) (n : TreeN) : I (orbit p c b x n) = feed p c x n := by
    cases n with
    | nil => rfl
    | cons i n =>
        cases i
        change I (step p c b (orbit p c b x n)) = B p (W n) x
        rw [step,right_slot,contact,untouched p c _ _ (inlet_orth p c _ _) (inlet_orth p c _ _)
            _ (turn_unit _),inlet_orbit,TreeN.zero_add]

theorem history (x : V p) (n : TreeN) :
    meter p c (orbit p c b x (s n)) =
        M (turn (pilot p c x * feed p c x n)) (meter p c (orbit p c b x n)) := by
    rw [orbit_succ,read,control,pilot_orbit,arrival]

end CNNA.LoadedContact

namespace CNNA.DurationBound

local notation "F" => TreeR QStar

def four : F := (𝟙+𝟙)+(𝟙+𝟙)

end CNNA.DurationBound
