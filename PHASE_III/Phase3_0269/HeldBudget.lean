import Phase3_0269.HeldTurns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns

namespace CNNA.HeldBudget

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "B" => omegaHaarCompletion_pair

def chordSum (u : C) (v : TreeN → C) : TreeN → F
    | [] => 𝟘
    | _::n => D (csub u (v n))+chordSum u v n

def baseCost (b : TreeN) : F := (𝟙+ -a b)*(𝟙+ -a b)

theorem count_succ (n : TreeN) : (natR (s n) : F)=𝟙+natR n := by
    unfold natR
    rw [← TreeN.add_one,natCast_add,natCast_one,ofQ_add,ofQ_one,add_comm]

theorem sum_cost (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN)
        (hu : r173RotationUnit u) (hv : ∀ k, r173RotationUnit (v k)) :
        (q b*q b)*inputPrefix (planned b u x v) n =
            (natR n*baseCost b+a b*chordSum u v n)*D x := by
    induction n with
    | nil =>
        change (q b*q b)*𝟘 = ((natR o : F)*baseCost b+a b*𝟘)*D x
        rw [show (natR o : F)=𝟘 from ofQ_zero,mul_zero,zero_mul,mul_zero,zero_add,zero_mul]
    | cons h n ih =>
        cases h
        have hreach := input_reaches b u (desired x v n) (desired x v (s n)) hu
        change driven b u (desired x v n) (planned b u x v n)=M (v n) (desired x v n) at hreach
        have hc := hold_cost b u (v n) (desired x v n) (planned b u x v n) hu (hv n) hreach
        rw [desired_norm x v hv] at hc
        change (q b*q b)*(D (planned b u x v n)+inputPrefix (planned b u x v) n) =
            (natR (s n)*baseCost b+a b*(D (csub u (v n))+chordSum u v n))*D x
        change (q b*q b)*D (planned b u x v n) = (baseCost b+a b*D (csub u (v n)))*D x at hc
        rw [left_distrib,hc,ih,← right_distrib,count_succ,
            right_distrib 𝟙 (natR n) (baseCost b),one_mul,left_distrib (a b),
            add_add_add_comm (baseCost b)]

theorem prefix_same (f g : Stream) (n : TreeN)
        (h : ∀ j, TreeN.PathLT j n → f j=g j) : inputPrefix f n=inputPrefix g n := by
    induction n with
    | nil => rfl
    | cons d n ih =>
        cases d
        change D (f n)+inputPrefix f n=D (g n)+inputPrefix g n
        rw [h n (TreeN.lt_succ_self n),ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self n)))]

variable (p : N) (c : SixArm.Site) (b : TreeN) (u x : C) (v : TreeN → C)

theorem actual_budget (n : TreeN) (hu : r173RotationUnit u) (hv : ∀ k, r173RotationUnit (v k)) :
        let y := HeldTurns.prepare p c b u x v n
        (q b*q b)*inputPrefix (SixArm.inlet p c y) n =
            (natR n*baseCost b+a b*chordSum u v n)*D x := by
    dsimp only
    unfold HeldTurns.prepare
    rw [prefix_same _ (planned b u x v) n
        (omega_prefix_realization p c x (planned b u x v) n).2.2.1]
    exact sum_cost b u x v n hu hv

theorem total_prepared (n : TreeN) :
        let y := HeldTurns.prepare p c b u x v n
        B p y y = D x+inputPrefix (planned b u x v) n :=
    prefix_prepare_energy p c x (planned b u x v) n

theorem held_throughput (n : TreeN) (hu : r173RotationUnit u) (hv : ∀ k, r173RotationUnit (v k)) :
        let y := HeldTurns.prepare p c b u x v n
        SixArm.score p c b u plus y n+SixArm.score p c b u minus y n =
            inputPrefix (planned b u x v) n := by
    intro y
    have h := omega_prefix_balance p c b u hu y n
    have hb : SixArm.bank p c y=x := (omega_prefix_realization p c x (planned b u x v) n).1
    have hp : inputPrefix (SixArm.inlet p c y) n=inputPrefix (planned b u x v) n :=
        prefix_same _ _ _ (omega_prefix_realization p c x (planned b u x v) n).2.2.1
    rw [bank_reaches p c b u x v n n hu (TreeN.le_refl n),desired_norm x v hv,
        hb,hp] at h
    have e := congrArg (fun w : F => -D x+w) h
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at e
    exact e

theorem released_bank (n k : TreeN) (hu : r173RotationUnit u) :
        let y := SixArm.path p c b u (HeldTurns.prepare p c b u x v n) n
        SixArm.bank p c (SixArm.path p c b u y k) =
            scaled (cl104Pow (a b) k) (outletPhase (desired x v n) u k) := by
    intro y
    change (SixArm.read p c (SixArm.path p c b u y k)).x=_
    rw [SixArm.read_path p c b u hu,JointStep.orbit b u _ (blank_after p c b u x v n hu)]
    change scaled (cl104Pow (a b) k) (outletPhase (SixArm.bank p c y) u k)=_
    rw [bank_reaches p c b u x v n n hu (TreeN.le_refl n)]

end CNNA.HeldBudget
