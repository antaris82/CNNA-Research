import Rot12Machine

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

variable {p : N} {c : Site} (r : Machine p c)
local notation "a" => cl104A r.b
local notation "β" => cl104Beta r.b
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm

def start (q : C) : TreeN → V p
    | [] => prepare p c (S r.charge q)
    | _::n => replace p c (start q n) n (-q.1,-q.2)

def run (q : C) (n : TreeN) : TreeN → V p
    | [] => start r q n
    | _::k => step r (run q n k)

def pulse (q : C) (n k : TreeN) : C := tape p c (run r q n (s k)) o

theorem run_succ (q : C) (n k : TreeN) :
    run r q n (s k) = step r (run r q n k) := rfl

theorem bank_initial (q : C) (n : TreeN) : bank p c (start r q n) = S r.charge q := by
    induction n with
    | nil => exact prepared p c _
    | cons d n ih => rw [start,same_source,ih]

theorem tape_initial (q : C) (n j : TreeN) : tape p c (start r q n) j = (𝟘,𝟘) := by
    induction n with
    | nil => exact (initial p c _).2 j
    | cons d n ih => rw [start,same_tape,ih]

theorem prepared_train (q : C) {n j : TreeN} (h : X j n) :
    inlet p c (start r q n) j = (-q.1,-q.2) := by
    induction n with
    | nil => exact False.elim (TreeN.not_lt_zero _ h)
    | cons d n ih =>
      cases d
      change X j (s n) at h
      rw [start]
      rcases TreeN.lt_or_eq_or_gt j n with hj|he|hf
      · rw [other_inlet p c _ (TreeN.ne_of_lt hj),ih hj]
      · rw [he,same_inlet]
      · exact False.elim (TreeN.not_lt_of_le (TreeN.le_of_lt_succ h) hf)

theorem initial_blank (q : C) {n j : TreeN} (h : L n j) :
    inlet p c (start r q n) j = (𝟘,𝟘) := by
    induction n with
    | nil =>
      have e := congrArg JointStep.State.inlet (read_prepare p c (S r.charge q))
      exact congrFun e j
    | cons d n ih =>
      cases d
      have hh := TreeN.lt_of_succ_le h
      rw [start,other_inlet p c _ (Ne.symm (TreeN.ne_of_lt hh)),ih (TreeN.le_of_lt hh)]

theorem opposite (v : C) : M O (-v.1,-v.2) = (-(M O v).1,-(M O v).2) := by
    simp only [r173RotationMul,mul_neg,neg_add]

theorem waiting_at (q : C) (n k j : TreeN) (h : X (k+j) n) :
    inlet p c (run r q n k) j = (-(turn q k).1,-(turn q k).2) := by
    induction k generalizing j with
    | nil =>
      change X (o+j) n at h
      rw [TreeN.zero_add] at h
      change inlet p c (start r q n) j = (-(turn q o).1,-(turn q o).2)
      rw [turn_zero,prepared_train r q h]
    | cons d k ih =>
      cases d
      change X (s k+j) n at h
      rw [TreeN.succ_add,← TreeN.add_succ] at h
      change inlet p c (run r q n (s k)) j = (-(turn q (s k)).1,-(turn q (s k)).2)
      rw [run_succ,stream_step,ih _ h,turn_succ,opposite]

theorem beyond (q : C) (n k j : TreeN) (h : L n (k+j)) :
    inlet p c (run r q n k) j = (𝟘,𝟘) := by
    induction k generalizing j with
    | nil =>
      change L n (o+j) at h
      rw [TreeN.zero_add] at h
      exact initial_blank r q h
    | cons d k ih =>
      cases d
      change L n (s k+j) at h
      rw [TreeN.succ_add,← TreeN.add_succ] at h
      change inlet p c (run r q n (s k)) j = _
      rw [run_succ,stream_step,ih _ h]
      simp only [r173RotationMul,mul_zero,neg_zero,add_zero]

theorem present (q : C) {n k : TreeN} (h : X k n) :
    inlet p c (run r q n k) o = (-(turn q k).1,-(turn q k).2) :=
    waiting_at r q n k o (by rwa [TreeN.add_zero])

theorem absent (q : C) {n k : TreeN} (h : L n k) :
    inlet p c (run r q n k) o = (𝟘,𝟘) :=
    beyond r q n k o (by rwa [TreeN.add_zero])

theorem balance (q : C) :
    JointStep.mix (JointStep.rotor r.b) (S r.charge q,(-q.1,-q.2)) = (S r.charge q,q) := by
    have first (x : F) : a*(r.charge*x) + -(β*(-x)) = r.charge*x := by
        rw [mul_neg,neg_neg,← mul_assoc,← right_distrib,restoration]
    have last (x : F) : β*(r.charge*x) + a*(-x) = x := by
        rw [← mul_assoc,r.tuned,right_distrib,one_mul,mul_neg,add_assoc,add_neg_cancel,add_zero]
    exact Prod.ext (Prod.ext (first _) (first _)) (Prod.ext (last _) (last _))

theorem rotate_scale (d : F) (z q : C) : M z (S d q) = S d (M z q) := by
    simp only [r179ComplexScale,r173RotationMul]
    rw [mul_left_comm z.1 d,mul_left_comm z.2 d,mul_left_comm z.2 d,mul_left_comm z.1 d,
        left_distrib d,left_distrib d,mul_neg]

theorem advance (x : V p) (z : C) (hb : bank p c x = S r.charge z)
    (hi : inlet p c x o = (-z.1,-z.2)) :
    bank p c (step r x) = S r.charge (M O z) ∧ tape p c (step r x) o = z := by
    have e := bank_write r x
    rw [hb,hi,JointStep.collision,balance,JointStep.turn] at e
    dsimp only at e
    rw [rotate_scale] at e
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem sustained (q : C) {n k : TreeN} (h : L k n) :
    bank p c (run r q n k) = S r.charge (turn q k) := by
    induction k with
    | nil =>
      change bank p c (start r q n) = S r.charge (turn q o)
      rw [turn_zero,bank_initial]
    | cons d k ih =>
      cases d
      have hk := TreeN.lt_of_succ_le h
      change bank p c (run r q n (s k)) = S r.charge (turn q (s k))
      rw [turn_succ,run_succ]
      exact (advance r _ _ (ih (TreeN.le_of_lt hk)) (present r q hk)).1

theorem emitted (q : C) {n k : TreeN} (h : X k n) :
    pulse r q n k = turn q k :=
    (advance r _ _ (sustained r q (TreeN.le_of_lt h)) (present r q h)).2

theorem energy (q : C) {n k : TreeN} (h : X k n) : D (pulse r q n k) = D q := by
    rw [emitted r q h,turn_norm]

end CNNA.PaperESource
