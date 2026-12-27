import Phase3_0269.StreamSynthesis
import Phase3_0269.TruncatedScores

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.JointStep CNNA.SixArmBudget

namespace CNNA.SixArmWordLedger

local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair

variable (p : N) (c : SixArm.Site) (b : TreeN) (u : C)

def unpath (x : V p) : TreeN → V p
    | [] => x
    | _::n => unpath (SixArm.back p c b u x) n

theorem word_pair (hu : r173RotationUnit u) (x y : V p) (n : TreeN) :
        B p (SixArm.path p c b u x n) (SixArm.path p c b u y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change B p (SixArm.step p c b u (SixArm.path p c b u x n))
            (SixArm.step p c b u (SixArm.path p c b u y n)) = B p x y
        rw [SixArm.pair p c b u hu,ih]

theorem unpath_path (hu : r173RotationUnit u) (x : V p) (n : TreeN) :
        unpath p c b u (SixArm.path p c b u x n) n = x := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change unpath p c b u (SixArm.back p c b u
            (SixArm.step p c b u (SixArm.path p c b u x n))) n = x
        rw [(SixArm.reversible p c b u hu _).1,ih]

theorem path_unpath (hu : r173RotationUnit u) (x : V p) (n : TreeN) :
        SixArm.path p c b u (unpath p c b u x n) n = x := by
    induction n generalizing x with
    | nil => rfl
    | cons d n ih =>
        cases d
        change SixArm.step p c b u (SixArm.path p c b u
            (unpath p c b u (SixArm.back p c b u x) n) n) = x
        rw [ih,(SixArm.reversible p c b u hu x).2]

def sumEnergy : TreeN → (TreeN → F) → F
    | [], _ => 𝟘
    | _::n, a => a o + sumEnergy n (fun j => a (s j))

theorem sum_tally (f : C → F) (a : Stream) (n : TreeN) :
        sumEnergy n (fun j => f (a j)) = tally f n a := by
    induction n generalizing a with
    | nil => rfl
    | cons d n ih =>
        cases d
        change f (a o) + sumEnergy n (fun j => f (tailS a j)) =
            f (a o) + tally f n (tailS a)
        rw [ih]

def packetTotal (x : V p) (n : TreeN) (d : Bool) : F :=
    sumEnergy n (fun j => E p (SixArm.project p c x j d))

theorem packet_sum (x : V p) (n : TreeN) :
        packetTotal p c x n false = tally plus n (SixArm.tape p c x) ∧
        packetTotal p c x n true = tally minus n (SixArm.tape p c x) := by
    unfold packetTotal
    rw [show (fun j => E p (SixArm.project p c x j false)) =
        (fun j => plus (SixArm.tape p c x j)) from funext (fun j => (SixArm.scores p c x j).1)]
    rw [show (fun j => E p (SixArm.project p c x j true)) =
        (fun j => minus (SixArm.tape p c x j)) from funext (fun j => (SixArm.scores p c x j).2)]
    exact ⟨sum_tally _ _ _,sum_tally _ _ _⟩

theorem arbitrary_snapshot (hu : r173RotationUnit u) (x : V p) (n : TreeN) :
        packetTotal p c (SixArm.path p c b u x n) n false = book plus b u (SixArm.read p c x) n ∧
        packetTotal p c (SixArm.path p c b u x n) n true = book minus b u (SixArm.read p c x) n := by
    obtain ⟨hl,hr⟩ := packet_sum p c (SixArm.path p c b u x n) n
    exact ⟨hl.trans (SixArm.score_eq p c b u hu plus x n),
        hr.trans (SixArm.score_eq p c b u hu minus x n)⟩

theorem arbitrary_balance (hu : r173RotationUnit u) (x : V p) (n : TreeN) :
        r173RotationNorm (SixArm.bank p c (SixArm.path p c b u x n)) +
        (packetTotal p c (SixArm.path p c b u x n) n false +
        packetTotal p c (SixArm.path p c b u x n) n true) =
        r173RotationNorm (SixArm.bank p c x) + inputPrefix (SixArm.inlet p c x) n := by
    obtain ⟨hl,hr⟩ := packet_sum p c (SixArm.path p c b u x n) n
    rw [hl,hr]
    exact omega_prefix_balance p c b u hu x n

theorem packet_score (x : V p) (n : TreeN) (d : Bool) :
        packetTotal p c (SixArm.path p c b u x n) n d =
            SixArm.score p c b u (CNNA.ReducedScores.weight d) x n := by
    cases d
    · exact (packet_sum p c (SixArm.path p c b u x n) n).1
    · exact (packet_sum p c (SixArm.path p c b u x n) n).2

theorem uniform_snapshot (x : V p) (k : TreeN) :
        ∃ m : TreeN, ∀ L, TreeN.PathLE m L →
        ∀ (site : SixArm.Site) (base : TreeN) (z : C), r173RotationUnit z →
        ∀ (n : TreeN) (d : Bool), CNNA.ReducedScores.Near k
            (packetTotal p site (SixArm.path p site base z
                (preparePrefix p site (SixArm.bank p site x) (SixArm.inlet p site x) L) n) n d)
            (packetTotal p site (SixArm.path p site base z x n) n d) := by
    obtain ⟨m,hm⟩ := CNNA.TruncatedScores.all_scores p x k
    refine ⟨m,?_⟩
    intro L hL site base z hz n d
    rw [packet_score,packet_score]
    exact hm L hL site base z hz n d

end CNNA.SixArmWordLedger
