import Phase3_0270.BornEffect

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling
open CNNA.JointStep CNNA.SixArmBudget CNNA.ReducedScores
open CNNA.BornEffect
namespace CNNA.BornTail

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "D" => r173RotationNorm
local notation "R" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

section Word
variable (p : N) (c : SixArm.Site) (b : TreeN) (u : C)
local notation "T" => SixArm.path p c b u
local notation "U" => SixArm.step p c b u
local notation "P" => effect p c b u
local notation "O" => slots p c
local notation "K" => SixArm.packet p c
local notation "Q" => SixArm.project p c

theorem path_add (x : V p) (m n : TreeN) : T x (m+n) = T (T x m) n := by
    induction n with
    | nil =>
        change T x (m+o) = T x m
        rw [TreeN.add_zero]
    | cons h n ih =>
        cases h
        change T x (m+s n) = U (T (T x m) n)
        rw [TreeN.add_succ]
        exact congrArg (SixArm.step p c b u) ih

theorem retained (hu : r173RotationUnit u) (x : V p) (m n : TreeN) :
        SixArm.tape p c (T x n) (m+n) = SixArm.tape p c x m := by
    induction n with
    | nil =>
        change SixArm.tape p c x (m+o) = _
        rw [TreeN.add_zero]
    | cons h n ih =>
        cases h
        change SixArm.tape p c (U (T x n)) (m+s n) = _
        rw [TreeN.add_succ,SixArm.retained p c b u hu,ih]

theorem transported (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x y : V p) :
        B p (Q (T x n) (m+n) d) (T y n) = B p (Q x m d) y := by
    rw [SixArm.project,SixArm.project,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,packet_axis,packet_axis,packet_axis,packet_axis,
        retained p c b u hu,retained p c b u hu]

theorem sum_split (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x y : V p) :
        B p (O d (m+n) (T x n)) (T y n) =
        B p (O d n (T x n)) (T y n) + B p (O d m x) y := by
    induction m with
    | nil =>
        change B p (O d n (T x n)) (T y n) =
            B p (O d n (T x n)) (T y n) + B p (Z p) y
        rw [omegaHaarCompletion_pair_zero_left,add_zero]
    | cons h m ih =>
        cases h
        rw [TreeN.cons_add,slots_succ,slots_succ,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_left,ih,transported p c b u hu,← add_assoc,
            add_comm (B p (Q x m d) y),add_assoc]

theorem shifted_vector (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x : V p) :
        T (P d (m+n) x) m = A p (P d n (T x m)) (O d m (T x m)) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_comm,
        ← path_pair p c b u hu n (T (P d (m+n) x) m) y,← path_add,
        path_effect p c b u hu,path_add,sum_split p c b u hu,← dual p c b u hu,
        omegaHaarCompletion_pair_comm p y,omegaHaarCompletion_pair_add_left]

theorem slots_invisible (d : Bool) (m : TreeN) (x y : V p)
        (hy : ∀ i, B p (K i d) y = 𝟘) : B p y (O d m x) = 𝟘 := by
    induction m with
    | nil => exact omegaHaarCompletion_pair_zero_right p y
    | cons h m ih =>
        cases h
        rw [slots_succ,omegaHaarCompletion_pair_add_right,ih,add_zero,SixArm.project,
            omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p y,hy,mul_zero]

theorem incoming_clean (d : Bool) (m : TreeN) (x y : V p) (j : TreeN) :
        SixArm.inlet p c (A p y (O d m x)) j = SixArm.inlet p c y j := by
    rw [SixArm.incoming_coords,SixArm.incoming_coords,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right]
    have h1 (i : TreeN) : B p (K i d) (SixArm.arriving p c.g.first j) = 𝟘 := by
        rw [SixArm.packet,r169Frame_pair_left,SixArm.disjoint_tape,
            (SixArm.other_tape p c i j).2,mul_zero,mul_zero,add_zero]
    have h2 (i : TreeN) : B p (K i d) (SixArm.arriving p c.g.second j) = 𝟘 := by
        rw [SixArm.packet,r169Frame_pair_left,SixArm.disjoint_tape,
            (SixArm.other_tape p c i j).1,mul_zero,mul_zero,add_zero]
    rw [slots_invisible p c d m x _ h1,slots_invisible p c d m x _ h2,add_zero,add_zero]

theorem path_inlet (hu : r173RotationUnit u) (x : V p) (m j : TreeN) :
        SixArm.inlet p c (T x m) j = SixArm.inlet p c x (m+j) := by
    have h := congrArg (fun w : State => w.inlet j) (SixArm.read_path p c b u hu x m)
    exact h.trans (inlet_clock b u (SixArm.read p c x) m j)

theorem shift (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x : V p) (j : TreeN) :
        SixArm.inlet p c (P d (m+n) x) (m+j) = SixArm.inlet p c (P d n (T x m)) j := by
    rw [← path_inlet p c b u hu,shifted_vector p c b u hu,incoming_clean]

theorem ledger (hu : r173RotationUnit u) (d : Bool) (m n : TreeN) (x : V p) :
        let z := T x m
        D (SixArm.bank p c (P d n z)) +
        inputPrefix (fun j => SixArm.inlet p c (P d (m+n) x) (m+j)) n =
        SixArm.score p c b u (weight d) z n := by
    intro z
    have h : (fun j => SixArm.inlet p c (P d (m+n) x) (m+j)) =
            SixArm.inlet p c (P d n z) := funext (shift p c b u hu d m n x)
    rw [h,← support p c b u hu,energy p c b u hu]

end Word
end CNNA.BornTail
