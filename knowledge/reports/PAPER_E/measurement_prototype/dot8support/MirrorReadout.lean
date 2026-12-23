import TwinMirror
import MirrorOverlap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.TwinMirror CNNA.JointStep CNNA.MirrorOverlap
namespace CNNA.MirrorReadout

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "R" => nativeOutletSurvival

inductive Slot (n : TreeN) where
    | bank
    | pulse (k j : TreeN) (eq : n = j ++ s k)

def index {n : TreeN} : Slot n → TreeN
    | .bank => n
    | .pulse k _ _ => k

def magnitude (b : TreeN) {n : TreeN} : Slot n → F
    | .bank => cl104Pow (cl104A b) n
    | .pulse k _ _ => cl104Beta b*cl104Pow (cl104A b) k

def weight (b : TreeN) {n : TreeN} : Slot n → F
    | .bank => cl104Pow (R b) n
    | .pulse k _ _ => outletMass (R b) k

def readSlot {n : TreeN} (w : JointStep.State) : Slot n → C
    | .bank => w.x
    | .pulse _ j _ => w.stored j

theorem magnitude_sq (b : TreeN) {n : TreeN} (j : Slot n) :
        magnitude b j*magnitude b j = weight b j := by
    cases j with
    | bank =>
        change cl104Pow (cl104A b) n*cl104Pow (cl104A b) n = cl104Pow (R b) n
        induction n with
        | nil => exact mul_one _
        | cons d n ih =>
            cases d
            change cl104Pow (cl104A b) (s n)*cl104Pow (cl104A b) (s n) = cl104Pow (R b) (s n)
            rw [cl104_pow_succ,cl104_pow_succ,mul_mul_mul_comm (cl104A b) _ (cl104A b),ih]
            rfl
    | pulse k j e => exact pulse_scale b k

theorem phase_scale (t : F) (z : C) (k : TreeN) :
        outletPhase (t,𝟘) z k = M (creal t) (outletPhase U z k) := by
    unfold outletPhase
    rw [r173Rotation_mul_comm U,r173Rotation_mul_one]
    rfl

theorem slot_read (b : TreeN) (z : C) (t : F) {n : TreeN} (j : Slot n) :
        readSlot (run b z (prepare (t,𝟘)) n) j =
             M (creal (magnitude b j*t)) (outletPhase U z (index j)) := by
    cases j with
    | bank =>
        change (run b z (prepare (t,𝟘)) n).x = _
        rw [JointStep.orbit b z _ (quiet_prepare _)]
        change M (creal (cl104Pow (cl104A b) n)) (outletPhase (t,𝟘) z n) = _
        rw [phase_scale,← r173Rotation_mul_assoc,← creal_mul]
        rfl
    | pulse k j e =>
        change (run b z (prepare (t,𝟘)) n).stored j = _
        have h : (run b z (prepare (t,𝟘)) n).stored j = pulse b z (prepare (t,𝟘)) k := by
            rw [e]
            exact protected_pulse b z _ k j
        rw [h,emission b z _ (quiet_prepare _)]
        change M (creal (cl104Beta b*cl104Pow (cl104A b) k)) (outletPhase (t,𝟘) z k) = _
        rw [phase_scale,← r173Rotation_mul_assoc,← creal_mul]
        rfl

variable (p : N) (b : TreeN) (z : C) (t : F)

def leftRead {n : TreeN} (j : Slot n) :=
    readSlot (SixArm.read p leftSite (TwinMirror.orbit p b z (preparation p t) n)) j
def rightRead {n : TreeN} (j : Slot n) :=
    readSlot (SixArm.read p rightSite (TwinMirror.orbit p b z (preparation p t) n)) j

theorem actual_left (hz : r173RotationUnit z) {n : TreeN} (j : Slot n) :
        leftRead p b z t j = M (creal (magnitude b j*t)) (outletPhase U z (index j)) := by
    unfold leftRead
    rw [prepared_orbit_left p b z hz,slot_read]

theorem actual_right (hz : r173RotationUnit z) {n : TreeN} (j : Slot n) :
        rightRead p b z t j = M (creal (magnitude b j*t)) (outletPhase U (I z) (index j)) := by
    unfold rightRead
    rw [prepared_orbit_right p b z hz,slot_read]

theorem actual_mirror (hz : r173RotationUnit z) {n : TreeN} (j : Slot n) :
        mirror (leftRead p b z t j) (rightRead p b z t j) =
            M (creal (weight b j*(t*t))) (csq (outletPhase U z (index j))) := by
    rw [actual_left p b z t hz, actual_right p b z t hz,paired,
        mul_mul_mul_comm (magnitude b j) t (magnitude b j),magnitude_sq]

theorem actual_norms (hz : r173RotationUnit z) {n : TreeN} (j : Slot n) :
        D (leftRead p b z t j) = weight b j*(t*t) ∧
        D (rightRead p b z t j) = weight b j*(t*t) := by
    have hu := outlet_phase_unit U z r173Rotation_one_unit hz (index j)
    have hv := outlet_phase_unit U (I z) r173Rotation_one_unit (r173Rotation_inv_unit z hz) (index j)
    rw [actual_left p b z t hz,actual_right p b z t hz,r173Rotation_norm_mul,r173Rotation_norm_mul,
        hu,hv,mul_one]
    have he : D (creal (magnitude b j*t)) = weight b j*(t*t) := by
        change D (magnitude b j*t,𝟘) = _
        rw [c106_scalar_norm,mul_mul_mul_comm (magnitude b j) t (magnitude b j),magnitude_sq]
    exact ⟨he,he⟩

def maskOverlap {n : TreeN} (L : List (Slot n)) : C :=
    csum L (fun j => mirror (leftRead p b z t j) (rightRead p b z t j))

theorem mask_exact (hz : r173RotationUnit z) {n : TreeN} (L : List (Slot n)) :
        maskOverlap p b z t L =
            csum L (fun j => M (creal (weight b j*(t*t))) (csq (outletPhase U z (index j)))) := by
    apply csum_congr
    intro j
    exact actual_mirror p b z t hz j

end CNNA.MirrorReadout
