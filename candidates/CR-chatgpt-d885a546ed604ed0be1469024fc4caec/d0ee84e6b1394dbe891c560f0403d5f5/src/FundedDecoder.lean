import FundedPhase

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ClosedReturn CNNA.SixArm
open CNNA.Radiative.DonorReload

namespace CNNA.FundedRead

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
variable (p : N) (c : Site) (b : TreeN)
local notation "H" => Radiative.DonorReload.next p c b
local notation "U" => Radiative.DonorReload.run p c b
local notation "G" => Radiative.step p c b
local notation "C" => Radiative.contact p c
local notation "I" => slot p c.toPorts
local notation "K" => bank p c.toPorts
local notation "Y" => record p c.toPorts
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
set_option maxHeartbeats 280000
set_option maxRecDepth 8192

local notation "f" => signal p c b
local notation "t" => traceCoeff b
local notation "Z" => tap p c
local notation "X" => start p c b
local notation "X₁" => H X
local notation "X₂" => H X₁
local notation "X₃" => H X₂
local notation "w" => (q*q)
local notation "r" => tailRead p c b
local notation "A" => CNNA.PaperFO6Concurrent.mode p c.g.first c.l o
local notation "M" => CNNA.PaperFO6Concurrent.mode p c.g.first c.l (s (s (s o)))

def validRead (z : V p) (j : TreeN) (u d : F) : Prop :=
    let x₆ := Z z j
    let x₅ := Z z (s j)
    let x₄ := Z z (s (s j))
    let x₃ := Z z (s (s (s j)))
    let x₂ := Z z (s (s (s (s j))))
    let x₁ := Z z (s (s (s (s (s j)))))
    area x₄ x₅ x₆ = u*area x₃ x₄ x₅ ∧
        (𝟙+ -(u*u))*d = square (u*(𝟙+u)*(x₂+𝟙)+ -x₃) + -square (u*x₁+ -𝟙)

theorem shift_start (x : V p) (n : TreeN) : U (H x) n = U x (s n) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U (H x) (s n) = U x (s (s n))
        rw [run_succ,ih,← run_succ]

theorem six_taps (j : TreeN) (u d : F) :
    let z := U X (s (s (s (s (s (s (s o))))))+j)
    validRead p c z j u d ↔
        u = a ∧ d = RadiativeEnergy.graphDebit p c X₂ (C X₂) := by
    have hc := stored_calibration p c b o j u
    have hd := actual_debit p c b (s (s (s j)))
    dsimp only at hc hd ⊢
    rw [shift_start,TreeN.add_succ,← TreeN.succ_add,TreeN.add_succ,
        ← TreeN.succ_add,TreeN.add_succ,← TreeN.succ_add,← TreeN.succ_add] at hd
    have he : 𝟙 + -(a*a) = w := by rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    have hn : w ≠ 𝟘 := by
        intro hz
        have hp := (beta_interval b).1
        rw [hz] at hp
        exact TreeR.lt_irrefl _ hp
    unfold validRead
    dsimp only
    rw [hc]
    constructor
    · rintro ⟨hu,hw⟩
      subst u
      rw [he] at hw
      exact ⟨rfl,TreeR.mul_left_cancel_of_ne hn (hw.trans hd.symm)⟩
    · rintro ⟨hu,hv⟩
      subst u
      subst d
      rw [he]
      exact ⟨rfl,hd⟩

theorem first_signal : f X₁ = a*(𝟙+w) := by
    have h := (three_taps p c b X₁ o).1
    have g := first_inlet_record p c b (s (s o))
    rw [TreeN.add_zero] at h
    rw [TreeN.add_succ,TreeN.add_succ,TreeN.add_zero] at g
    rw [h.symm.trans g,(first_cycle p c b q).2.2.2.2.2.2,← mul_assoc,mul_comm q a,
        mul_assoc,left_distrib,mul_one,add_comm]

theorem carrier_residual :
    B p A X₃ = 𝟘 ∧ B p M X₃ = -(q*w) ∧ square (B p M X₃) = f X₃ := by
    obtain ⟨hi,hj,_⟩ := inputs p c b
    have hk : K X₂ = -(q*w) := by
        apply TreeR.mul_left_cancel_of_ne (cl104_beta_ne_zero b)
        have he : a*a + w = 𝟙 := (add_comm _ _).trans (cl104_beta_sq b)
        rw [before,first_signal,hi,mul_neg,← mul_assoc q q,← mul_assoc a a]
        have ha : a*a = 𝟙+ -w := by rw [← he,add_assoc,add_neg_cancel,add_zero]
        rw [ha]
        let z := PE.var o
        exact fast_sound (lookup [w]) (show fastCheck ((PE.one+ -z)*(PE.one+z)+ -PE.one)
            (-(z*z)) = true from by decide +kernel)
    have hu : LoadedContact.pilot p c X₂*I X₂ = -𝟙 := by
        rw [hj,next_pilot,next_pilot,(start_reads p c b).2.2.1,one_mul]
    have hm : B p M X₃ = -(q*w) :=
        (next_donor p c b X₂).trans ((contact_minus p c X₂ hu).1.trans hk)
    refine ⟨(next_reserve p c b X₂).trans (two_inlet_ready p c b).2,hm,?_⟩
    rw [hm,square,neg_mul_neg,mul_mul_mul_comm q w q w,third_value]

theorem persistent_stock (n : TreeN) :
    let x := U X (s (s (s n)))
    square (B p A x) + square (B p M x) = f X₃ := by
    induction n with
    | nil =>
        change square (B p A (U X (s (s (s o))))) + square (B p M (U X (s (s (s o))))) = _
        rw [run_succ,run_succ,run_succ,run_zero,(carrier_residual p c b).1,
            (carrier_residual p c b).2.2]
        unfold square
        rw [zero_mul,zero_add]
    | cons h n ih =>
        cases h
        have hs := quiet_swap p c b _ (inlet_tail p c b n)
        change square (B p A (U X (s (s (s (s n)))))) + square (B p M (U X (s (s (s (s n)))))) = _
        rw [run_succ,hs.1,hs.2,add_comm]
        exact ih

end CNNA.FundedRead
