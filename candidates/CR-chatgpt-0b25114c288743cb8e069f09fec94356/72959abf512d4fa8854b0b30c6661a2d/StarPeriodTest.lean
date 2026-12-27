import DatedObserver
import Phase3_0224.CL222SharedTicks

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal LocalStar.Rootless.PortBridge

namespace CNNA.JointTransport

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "four" => s (s TreeN.two)
local notation "g" => apparatus
local notation "c" => ffRecordSelfAmplitude g u
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "D" => ffDRPRecordCoordinates p g
local notation "T" => ffDRPProtectedRound p g u
local notation "W" => ffDRPProtectedRounds p g u
local notation "A" => omegaHaarCompletion_add p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks

def advances (U : H → H) (x : H) (read : H → TreeN) : Prop :=
    ∀ n : TreeN, read (SharedTicks.run U x n) = n

theorem no_periodic_read (U : H → H) (h : ∀ x, triple U (triple U x) = x)
    (x : H) (read : H → TreeN) : ¬ advances p U x read := by
    intro hr
    have e : read (triple U (triple U x)) = s (s four) := hr (s (s four))
    have r : read x = o := hr o
    rw [h,r] at e
    cases e

theorem parent_child_obstruction (i : Child (r248Arity o)) (x : H) (f : H → TreeN) :
    ¬ advances p (W0 p) x f ∧ ¬ advances p (W1 p i) x f :=
    ⟨no_periodic_read p _ (first_square p) x f,no_periodic_read p _ (second_square p i) x f⟩

theorem six_exclusion (k n : TreeN) :
    world p k (s (s (s (s (s (s n)))))) ≠ world p k n := by
    intro e
    have h := two_hits p k n false
    rw [← e] at h
    have q := (locate p k _ _ false).mp h
    have l (m : TreeN) : TreeN.PathLT m (s (s m)) :=
        TreeN.lt_trans (TreeN.lt_succ_self m) (TreeN.lt_succ_self _)
    exact TreeN.ne_of_lt (TreeN.lt_trans (l n) (TreeN.lt_trans (l _) (l _))) q

theorem no_fixed_simulation (U : H → H) (h : ∀ x, triple U (triple U x) = x)
    (decode : H → H) (x : H) (k n : TreeN) :
    ¬ ∀ t, decode (SharedTicks.run U x t) = world p k (t+n) := by
    intro f
    have e : decode (triple U (triple U x)) = world p k (s (s (s (s (s (s n)))))) :=
        f (s (s four))
    have e0 : decode x = world p k n := f o
    rw [h,e0] at e
    exact six_exclusion p k n e.symm

theorem compulsory_change (i : Child (r248Arity o)) (decode : H → H) (x : H) (k n : TreeN) :
    (¬ ∀ t, decode (SharedTicks.run (W0 p) x t) = world p k (t+n)) ∧
    (¬ ∀ t, decode (SharedTicks.run (W1 p i) x t) = world p k (t+n)) :=
    ⟨no_fixed_simulation p _ (first_square p) decode x k n,
        no_fixed_simulation p _ (second_square p i) decode x k n⟩

end CNNA.JointTransport
