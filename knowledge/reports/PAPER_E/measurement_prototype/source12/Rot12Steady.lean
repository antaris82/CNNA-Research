import Rot12Match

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


def evolve (x : V p) : TreeN → V p
    | [] => x
    | _::k => step r (evolve x k)

def stable (x : V p) : Prop :=
    D (bank p c (step r x)) = D (bank p c x) ∧
    D (bank p c (step r (step r x))) = D (bank p c x)

def uniform (c : Site) (x : V p) (q : C) (n : TreeN) : Prop :=
    ∀ j, X j n → inlet p c x j = (-q.1,-q.2)

theorem evolve_succ (x : V p) (k : TreeN) :
    evolve r x (s k) = step r (evolve r x k) := rfl

theorem on_start (q : C) (n k : TreeN) : evolve r (start r q n) k = run r q n k := by
    induction k with
    | nil => rfl
    | cons d k ih =>
        cases d
        change evolve r _ (s k) = run r q n (s k)
        rw [evolve_succ,run_succ,ih]

theorem reaches (x : V p) (v : C) (k j : TreeN)
    (h : inlet p c x (k+j) = v) :
    inlet p c (evolve r x k) j = turn v k := by
    induction k generalizing j with
    | nil =>
        change inlet p c x (o+j) = v at h
        rw [TreeN.zero_add] at h
        change inlet p c x j = turn v o
        rw [turn_zero,h]
    | cons d k ih =>
        cases d
        change inlet p c x (s k+j) = v at h
        rw [TreeN.succ_add,← TreeN.add_succ] at h
        change inlet p c (evolve r x (s k)) j = turn v (s k)
        rw [evolve_succ,stream_step,ih _ h,turn_succ]

theorem opposite_turn (q : C) (k : TreeN) :
    turn (-q.1,-q.2) k = (-(turn q k).1,-(turn q k).2) := by
    simp only [turn,r173RotationMul,mul_neg,neg_add]

theorem advance_supply (x : V p) (q : C) (k : TreeN) (h : inlet p c x k = (-q.1,-q.2)) :
    inlet p c (evolve r x k) o = (-(turn q k).1,-(turn q k).2) := by
    rw [reaches r x (-q.1,-q.2) _ _ (by rwa [TreeN.add_zero]),opposite_turn]

theorem entrained (x : V p) (q : C) {n : TreeN}
    (h : uniform c x q n) (hb : bank p c x = S r.charge q) {k : TreeN} (hk : L k n) :
    bank p c (evolve r x k) = S r.charge (turn q k) := by
    induction k with
    | nil =>
        change bank p c x = S r.charge (turn q o)
        rw [turn_zero,hb]
    | cons d k ih =>
        cases d
        have h' := TreeN.lt_of_succ_le hk
        change bank p c (evolve r x (s k)) = S r.charge (turn q (s k))
        rw [turn_succ,evolve_succ]
        exact (advance r _ _ (ih (TreeN.le_of_lt h')) (advance_supply r x q k (h k h'))).1

theorem two_samples (x : V p) (q : C) {n : TreeN}
    (hn : L TreeN.two n) (h : uniform c x q n) :
    stable r x ↔ bank p c x = S r.charge q :=
    steady_iff r x q (h _ (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ _) hn))
        (h _ (TreeN.lt_of_succ_le hn))

theorem steady_source (x : V p) (q : C) {n : TreeN}
    (hn : L TreeN.two n) (h : uniform c x q n) (he : stable r x) :
    ∀ k, X k n →
      tape p c (evolve r x (s k)) o = turn q k ∧
      D (bank p c (evolve r x (s k))) = D (bank p c x) := by
    intro k hk
    have hu := (two_samples r x q hn h).1 he
    have h₀ := entrained r x q h hu (TreeN.le_of_lt hk)
    refine ⟨(advance r _ _ h₀ (advance_supply r x q k (h k hk))).2,?_⟩
    rw [entrained r x q h hu (TreeN.succ_le_of_lt hk),hu,norm_scale,norm_scale,turn_norm]

theorem startup (q : C) {n : TreeN} (hn : L TreeN.two n) :
    uniform c (start r q n) q n ∧ stable r (start r q n) := by
    have h : uniform c (start r q n) q n := fun _ h => prepared_train r q h
    exact ⟨h,(two_samples r _ q hn h).2 (bank_initial r q n)⟩

end CNNA.PaperESource
