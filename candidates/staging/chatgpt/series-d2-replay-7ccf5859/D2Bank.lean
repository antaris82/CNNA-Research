import Phase3_0269.HeldRefinement

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.SeriesD2Bank

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "a" => cl104A
local notation "q" => cl104Beta

def paid (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n : TreeN) : F :=
    inputPrefix (SixArm.inlet p c (HeldTurns.prepare p c b u x v n)) n

theorem chord_order (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v w : TreeN → C) (n : TreeN) (hu : r173RotationUnit u)
        (hv : ∀ j, r173RotationUnit (v j)) (hw : ∀ j, r173RotationUnit (w j))
        (h : chordSum u v n ≤ chordSum u w n) :
        paid p c b u x v n ≤ paid p c b u x w n := by
    unfold paid
    have h₁ := HeldRefinement.actual_cost_split p c b u x v n hu hv
    have h₂ := HeldRefinement.actual_cost_split p c b u x w n hu hw
    dsimp only at h₁ h₂
    rw [h₁,h₂]
    apply TreeR.add_le_add_left
    have h₃ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (native_outlet_amplitude_pos b)) h
    have h₄ := TreeR.mul_le_mul_of_nonneg_left (HeldRefinement.recip_nonneg b) h₃
    have h₅ := TreeR.mul_le_mul_of_nonneg_left (norm_nonneg x) h₄
    rw [mul_comm (D x),mul_comm (D x)] at h₅
    exact h₅

theorem uniform_chords (u w : C) (n : TreeN) :
        chordSum u (fun _ => w) n = natR n * D (csub u w) := by
    induction n with
    | nil =>
        change (𝟘 : F) = natR o * D (csub u w)
        rw [show (natR o : F) = 𝟘 from ofQ_zero,zero_mul]
    | cons h n ih =>
        cases h
        change D (csub u w) + chordSum u (fun _ => w) n = natR (s n) * D (csub u w)
        rw [HeldBudget.count_succ,right_distrib,one_mul,ih]

theorem uniform_run (p : N) (c : SixArm.Site) (b : TreeN) (u x w : C)
        (n : TreeN) (hu : r173RotationUnit u) (hw : r173RotationUnit w) :
        let v : TreeN → C := fun _ => w
        let y := HeldTurns.prepare p c b u x v n
        SixArm.bank p c (SixArm.path p c b u y n) = desired x v n ∧
        (q b * q b) * paid p c b u x v n =
            (natR n * baseCost b + a b * (natR n * D (csub u w))) * D x := by
    dsimp only
    refine ⟨bank_reaches p c b u x (fun _ => w) n n hu (TreeN.le_refl n),?_⟩
    have h := actual_budget p c b u x (fun _ => w) n hu (fun _ => hw)
    dsimp only at h
    rw [uniform_chords] at h
    exact h

theorem signed_endpoint (p : N) (c : SixArm.Site) (b : TreeN) (u x w t : C)
        (n : TreeN) (hu : r173RotationUnit u) :
        SixArm.bank p c (SixArm.path p c b u (HeldTurns.prepare p c b u x (fun _ => w) n) n) = t ↔
            desired x (fun _ => w) n = t := by
    rw [bank_reaches p c b u x (fun _ => w) n n hu (TreeN.le_refl n)]

end CNNA.SeriesD2Bank
