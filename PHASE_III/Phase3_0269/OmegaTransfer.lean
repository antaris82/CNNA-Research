import Phase3_0269.SixArmBridge
import Phase3_0269.TwoPulse

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.JointStep

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def tally (f : C → F) : TreeN → Stream → F
    | [], _ => 𝟘
    | _::n, a => f (a o)+tally f n (tailS a)

theorem final_read (b : TreeN) (u : C) (w : State) (f : C → F) (n : TreeN) :
        tally f n (run b u w n).stored = book f b u w n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change f (pulse b u w n)+tally f n (run b u w n).stored =
            f (pulse b u w n)+book f b u w n
        rw [ih]

theorem tally_nonneg (f : C → F) (hf : ∀ z, 𝟘 ≤ f z) (n : TreeN) (a : Stream) :
        𝟘 ≤ tally f n a := by
    induction n generalizing a with
    | nil => exact TreeR.le_refl _
    | cons d n ih => exact c109_add_nonneg (hf _) (ih _)

theorem grow (b : TreeN) (u : C) (w : State) (f : C → F) (hf : ∀ z, 𝟘 ≤ f z) (n : TreeN) :
        book f b u w n ≤ book f b u w (s n) := by
    have hh := TreeR.add_le_add_right (book f b u w n) (hf (pulse b u w n))
    rw [zero_add] at hh
    exact hh

theorem lifetime_gap (b : TreeN) (u : C) (w : State) (hw : quiet w)
        (hx : r173RotationUnit w.x) (n : TreeN) :
        gap b u*gap b u ≤ book plus b u w (s (s n))*book minus b u w (s (s n)) := by
    have hp : ∀ z, 𝟘 ≤ plus z := fun _ =>
        c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)
    have hm : ∀ z, 𝟘 ≤ minus z := fun _ =>
        c109_mul_nonneg (c109_mul_self_nonneg _) (TreeR.le_of_lt c109_half_pos)
    have nn (f : C → F) (hf : ∀ z, 𝟘 ≤ f z) (k : TreeN) : 𝟘 ≤ book f b u w k := by
        rw [← final_read]
        exact tally_nonneg f hf _ _
    induction n with
    | nil => exact two_tick_gap b u w hw hx
    | cons d n ih =>
        cases d
        have h₁ := TreeR.mul_le_mul_of_nonneg_left (nn plus hp (s (s n))) (grow b u w minus hm (s (s n)))
        have h₂ := TreeR.mul_le_mul_of_nonneg_left (nn minus hm (s (s (s n)))) (grow b u w plus hp (s (s n)))
        rw [mul_comm (book minus _ _ _ _) _,mul_comm (book minus _ _ _ _) _] at h₂
        exact TreeR.le_trans ih (TreeR.le_trans h₁ h₂)

end CNNA.JointStep

namespace CNNA.SixArm
open CNNA.JointStep

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "U" => r173RotationOne
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
variable (p : N) (c : Site) (b : TreeN) (u : C)

def score (f : C → F) (x : V p) (n : TreeN) : F :=
    tally f n (tape p c (path p c b u x n))

theorem score_eq (hu : r173RotationUnit u) (f : C → F) (x : V p) (n : TreeN) :
        score p c b u f x n = book f b u (read p c x) n := by
    change tally f n (read p c (path p c b u x n)).stored = _
    rw [read_path p c b u hu,final_read]

theorem snapshot (hu : r173RotationUnit u) (v : C) (hv : r173RotationUnit v) (n : TreeN) :
        score p c b u plus (prepare p c v) n = leftSum b v u n ∧
        score p c b u minus (prepare p c v) n = rightSum b v u n := by
    rw [score_eq p c b u hu,score_eq p c b u hu,read_prepare]
    exact sampling b u hu (JointStep.prepare v) (quiet_prepare _) hv n

theorem joint_ledger (hu : r173RotationUnit u) (v : C) (hv : r173RotationUnit v) (n : TreeN) :
        score p c b u plus (prepare p c v) n + score p c b u minus (prepare p c v) n +
        cl104Pow (R b) n = 𝟙 := by
    obtain ⟨hl,hr⟩ := snapshot p c b u hu v hv n
    rw [hl,hr]
    exact (outlet_register_prefix (R b) v u n).2.2

theorem protected_gap (hu : r173RotationUnit u) (v : C) (hv : r173RotationUnit v) (n : TreeN) :
        gap b u*gap b u ≤ score p c b u plus (prepare p c v) (s (s n)) *
            score p c b u minus (prepare p c v) (s (s n)) := by
    rw [score_eq p c b u hu,score_eq p c b u hu,read_prepare]
    exact lifetime_gap b u (JointStep.prepare v) (quiet_prepare _) hv n

theorem native_two_forever (v : C) (hv : r173RotationUnit v) (n : TreeN) :
        𝟘 < score p six b (rotor b) plus (prepare p six v) (s (s n)) *
            score p six b (rotor b) minus (prepare p six v) (s (s n)) :=
    TreeR.lt_of_lt_of_le (native_gap_pos b) (protected_gap p six b (rotor b) (rotor_unit b) v hv n)

def beat (base reference : TreeN) : C := M (rotor reference) (r173RotationInv (rotor base))

theorem beat_unit (base reference : TreeN) : r173RotationUnit (beat base reference) :=
    r173Rotation_mul_unit _ _ (rotor_unit _) (r173Rotation_inv_unit _ (rotor_unit _))

theorem conditional_transfer (phase : TreeN → C) (window : TreeN → TreeN)
        (hz : ∀ k, r173RotationUnit (phase k))
        (hd : CConverges (fun k => M (creal (scaleArity k)) (momentDenominator (R k) (phase k))) limitD)
        (hn : LongWindow window) :
        ConvergesTo (fun k => score p six k (phase k) plus (prepare p six U) (window k))
            ((𝟙 + limitMoment.2) * c109Half) ∧
        ConvergesTo (fun k => score p six k (phase k) minus (prepare p six U) (window k))
            ((𝟙 + -limitMoment.2) * c109Half) := by
    have hl := fun k => (snapshot p six k (phase k) (hz k) U r173Rotation_one_unit (window k)).1
    have hr := fun k => (snapshot p six k (phase k) (hz k) U r173Rotation_one_unit (window k)).2
    rw [funext hl,funext hr]
    exact diagonal_register_limit phase window hz hd hn

end CNNA.SixArm
