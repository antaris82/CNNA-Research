import Phase3_0261.CL288JointStep
import Phase3_0264.SixArm

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
namespace CNNA.SixArm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ewBridgeOutletStep
local notation "a" => cl104A
local notation "q" => cl104Beta
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

section Word
variable (p : N) (c : Site) (b : TreeN) (z : C)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => cl104U p g c.k
local notation "W" => cl104U p h c.l
local notation "R" => T p g c.k b
local notation "L" => T p h c.l b
local notation "J" => r174AmbientRotation p U W z


def inlet (x : V p) : TreeN → C
    | [] => (B p (X p g o) x,B p (X p h o) x)
    | _::j => (B p (Y p g j) x,B p (Y p h j) x)

def read (x : V p) : JointStep.State := ⟨bank p c x,inlet p c x,tape p c x⟩

theorem read_bank (x : V p) :
    bank p c (step p c b z x) =
        (JointStep.collision b z (bank p c x,inlet p c x o)).1 := by
    have hu := (single p g c.k c.ko c.ki b x).1
    have hw := (single p h c.l c.so c.si b (R x)).1
    have e₁ : B p U (L (R x)) = B p U (R x) :=
        cross_read p h c.l c.so b _ c.k c.lo c.li (Ne.symm c.sep) o
    have e₂ : B p W (R x) = B p W x :=
        cross_read p g c.k c.ko b _ c.l c.fo c.fi c.sep o
    have e₃ : B p (X p h o) (R x) = B p (X p h o) x :=
        cross_read p g c.k c.ko b _ c.g.secondOut (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo o
    rw [e₂,e₃] at hw
    have hh := r174AmbientRotation_coord p U W (L (R x)) (frame p c) z
    rw [omegaHaarCompletion_pair_comm p _ U,omegaHaarCompletion_pair_comm p _ W,
        omegaHaarCompletion_pair_comm p (L (R x)) U,omegaHaarCompletion_pair_comm p (L (R x)) W,
        e₁,hu,hw] at hh
    exact hh


theorem read_fresh (hz : r173RotationUnit z) (x : V p) :
    tape p c (step p c b z x) o =
        (JointStep.collision b z (bank p c x,inlet p c x o)).2 := by
    have hu := (single p g c.k c.ko c.ki b x).2
    have hw := (single p h c.l c.so c.si b (R x)).2
    have e₁ : B p (X p g (s o)) (L (R x)) = B p (X p g (s o)) (R x) :=
        cross_read p h c.l c.so b _ c.g.first.out c.g.outOut c.g.outIn c.fo (s o)
    have e₂ : B p W (R x) = B p W x :=
        cross_read p g c.k c.ko b _ c.l c.fo c.fi c.sep o
    have e₃ : B p (X p h o) (R x) = B p (X p h o) x :=
        cross_read p g c.k c.ko b _ c.g.secondOut (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo o
    rw [e₂,e₃] at hw
    exact Prod.ext ((rotor_read p c z hz _ c.g.first.out c.ko c.fo (s o)).trans (e₁.trans hu))
        ((rotor_read p c z hz _ c.g.secondOut c.lo c.so (s o)).trans hw)


theorem read_input (hz : r173RotationUnit z) (x : V p) :
    inlet p c (step p c b z x) = JointStep.tailS (inlet p c x) := by
    funext j
    have e₂ (k : TreeN) : B p (Y p h k) (R x) = B p (Y p h k) x :=
        cross_read p g c.k c.ko b x c.g.secondIn (Ne.symm c.g.outIn)
            (Ne.symm c.g.inIn) c.li k
    cases j with
    | nil =>
        have hu := cl104_step_pair p g c.k c.ko b (Y p g o) x
        have hw := cl104_step_pair p h c.l c.so b (Y p h o) (R x)
        rw [cl104_step_w0 p g c.k c.ki] at hu
        rw [cl104_step_w0 p h c.l c.si,e₂] at hw
        have e₁ := cross_read p h c.l c.so b (R x) c.g.first.out c.g.outOut c.g.outIn c.fo o
        exact Prod.ext ((rotor_read p c z hz _ c.g.first.out c.ko c.fo o).trans (e₁.trans hu))
            ((rotor_read p c z hz _ c.g.secondOut c.lo c.so o).trans hw)
    | cons d j =>
        cases d
        have hu := cl104_step_pair p g c.k c.ko b (Y p g (s j)) x
        have hw := cl104_step_pair p h c.l c.so b (Y p h (s j)) (R x)
        rw [cl104_step_ws p g c.k c.ki] at hu
        rw [cl104_step_ws p h c.l c.si,e₂] at hw
        have e₁ := cross_read p h c.l c.so b (R x) c.g.first.inlet c.g.inOut c.g.inIn c.fi j
        exact Prod.ext ((rotor_read p c z hz _ c.g.first.inlet c.ki c.fi j).trans (e₁.trans hu))
            ((rotor_read p c z hz _ c.g.secondIn c.li c.si j).trans hw)

theorem read_step (hz : r173RotationUnit z) (x : V p) :
    read p c (step p c b z x) = JointStep.step b z (read p c x) := by
    unfold read JointStep.step
    dsimp only
    rw [read_bank,read_input p c b z hz]
    congr 1
    funext j
    cases j with
    | nil => exact read_fresh p c b z hz x
    | cons d j => cases d; exact retained p c b z hz x j

theorem read_prepare (u : C) : read p c (prepare p c u) = JointStep.prepare u := by
    obtain ⟨hh,ht⟩ := initial p c u
    have hi : inlet p c (prepare p c u) = fun _ => czero := by
        funext j
        cases j with
        | nil => exact Prod.ext hh.2.1 hh.2.2
        | cons d j => cases d; exact Prod.ext (hh.1 j).1 (hh.1 j).2
    unfold read JointStep.prepare
    rw [prepared,hi,funext ht]
    rfl

def path (x : V p) : TreeN → V p
    | [] => x
    | _::n => step p c b z (path x n)

theorem read_path (hz : r173RotationUnit z) (x : V p) (n : TreeN) :
    read p c (path p c b z x n) = JointStep.run b z (read p c x) n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change read p c (step p c b z (path p c b z x n)) = JointStep.step b z (JointStep.run b z _ n)
        rw [read_step p c b z hz,ih]

end Word
end CNNA.SixArm
