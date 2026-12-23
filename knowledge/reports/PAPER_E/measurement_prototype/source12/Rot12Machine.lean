import Rot12Layer

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
open CNNA.PaperFNativeSampling CNNA.PaperEPrototype
namespace CNNA.PaperESource

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "X" => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Machine (p : N) (c : Site) where
    b : TreeN
    real : CSeq QStar
    imag : CSeq QStar
    angle : coord real imag = O
    charge : F
    tuned : cl104Beta b * charge = 𝟙 + cl104A b

theorem leak_pos (b : TreeN) : 𝟘 < cl104Beta b * cl104Beta b := by
    rw [cl104_beta_sq_rational,← ofQ_zero]
    exact ofQ_lt_ofQ (cl104_beta_sq_pos b)

theorem leak_ne (b : TreeN) : cl104Beta b ≠ 𝟘 := by
    intro h
    have e := leak_pos b
    rw [h,mul_zero] at e
    exact TreeR.lt_irrefl _ e

theorem exists_machine (p : N) (c : Site) (b : TreeN) : ∃ r : Machine p c, r.b = b := by
    obtain ⟨a,ha⟩ := TreeR.exists_rep (O).1
    obtain ⟨d,hd⟩ := TreeR.exists_rep (O).2
    obtain ⟨w,hw⟩ := TreeR.exists_inv_of_apart (Or.inr (leak_pos b))
    refine ⟨⟨b,a,d,Prod.ext ha hd,cl104Beta b * w * (𝟙+cl104A b),?_⟩,rfl⟩
    rw [← mul_assoc,← mul_assoc,hw,one_mul]

variable {p : N} {c : Site} (r : Machine p c)
local notation "a" => cl104A r.b
local notation "β" => cl104Beta r.b

theorem restoration : a * r.charge + β = r.charge := by
    apply TreeR.mul_left_cancel_of_ne (leak_ne r.b)
    rw [left_distrib,mul_left_comm β a,r.tuned,left_distrib,mul_one,add_assoc,
        add_comm (a*a),cl104_beta_sq,add_comm a]

theorem angle_unit : r173RotationUnit (coord r.real r.imag) := by
    rw [r.angle]
    exact cr1aef_unit _

def spin := limitLayer p (waiting c) false r.real r.imag (angle_unit r)
def unspin := limitLayer p (waiting c) false r.real (negSeq r.imag) (inverse_unit _ _ (angle_unit r))

def step (x : V p) : V p := SixArm.step p c r.b O (spin r x)
def back (x : V p) : V p := unspin r (SixArm.back p c r.b O x)

theorem step_pair (x y : V p) : B p (step r x) (step r y) = B p x y := by
    rw [step,step,SixArm.pair p c r.b O (cr1aef_unit o)]
    exact plane_pair p (waiting c) _ _ _ _ _

theorem step_inverse (x : V p) : back r (step r x) = x ∧ step r (back r x) = x := by
    have e := SixArm.reversible p c r.b O (cr1aef_unit o)
    unfold step back
    constructor
    · rw [(e _).1]
      exact limit_inverse p (waiting c) false r.real r.imag (angle_unit r) x
    · rw [spin,unspin,inverse_other]
      exact (e x).2

theorem step_adjoint (x y : V p) : B p x (step r y) = B p (back r x) y := by
    have e := step_pair r (back r x) y
    rw [(step_inverse r x).2] at e
    exact e

theorem step_add (x y : V p) : step r (A p x y) = A p (step r x) (step r y) := by
    apply omegaHaarCompletion_pair_ext p
    intro k
    rw [step_adjoint,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        step_adjoint,step_adjoint]

theorem step_scale (u : F) (x : V p) :
    step r (omegaHaarCompletion_scale p u x) = omegaHaarCompletion_scale p u (step r x) := by
    apply omegaHaarCompletion_pair_ext p
    intro k
    rw [step_adjoint,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        step_adjoint]

theorem bank_write (x : V p) :
    (bank p c (step r x),tape p c (step r x) o) =
       JointStep.collision r.b O (bank p c x,inlet p c x o) := by
    have e := spectators p c r.real r.imag (angle_unit r) x
    unfold step spin
    rw [read_bank,read_fresh p c r.b O (cr1aef_unit o),e.1,e.2.2]

theorem stream_step (x : V p) (j : TreeN) :
    inlet p c (step r x) j = M O (inlet p c x (s j)) := by
    rw [step,read_input p c r.b O (cr1aef_unit o),JointStep.tailS,spin,layer_inlet,r.angle]

theorem kept (x : V p) (j : TreeN) : tape p c (step r x) (s j) = tape p c x j := by
    rw [step,retained p c r.b O (cr1aef_unit o)]
    exact congrFun (spectators p c r.real r.imag (angle_unit r) x).2.1 j

end CNNA.PaperESource
