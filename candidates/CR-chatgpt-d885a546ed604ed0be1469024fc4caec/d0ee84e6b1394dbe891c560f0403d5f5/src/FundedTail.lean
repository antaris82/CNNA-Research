import FundedRead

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
local notation "W" => ffLateralIn p c.g.second
local notation "A" => CNNA.PaperFO6Concurrent.mode p c.g.first c.l o
local notation "M" => CNNA.PaperFO6Concurrent.mode p c.g.first c.l (s (s (s o)))
local notation "X₁" => H X
local notation "X₂" => H X₁
local notation "X₃" => H X₂
local notation "w" => (q*q)

theorem inlet_tail (n : TreeN) : I (U X (s (s (s n)))) = 𝟘 := by
    rw [run_arrival]
    change B p (W (s (s n))) X = 𝟘
    have hn : s (s n) ≠ s o := by intro he; cases he
    rw [start_read,(prepared_reads p c q q 𝟙 𝟘 𝟙).2.2.2.2.2.2.2 (s n),
        cl104_gWWne p c.g.second _ _ hn,mul_zero,add_zero]

theorem inputs : I X₁ = 𝟙 ∧ I X₂ = -𝟙 ∧ I X₃ = 𝟘 := by
    obtain ⟨_,_,_,_,_,_,hw,ht⟩ := start_reads p c b
    constructor
    · rw [next_slot,hw]
    constructor
    · rw [next_slot,next_inlet,ht]
    · have h := inlet_tail p c b o
      rw [run_succ,run_succ,run_succ,run_zero] at h
      exact h

theorem actual_debit (j : TreeN) :
    let z := U X₁ (s (s (s o))+j)
    (q*q)*RadiativeEnergy.graphDebit p c X₂ (C X₂) =
        square (t*(Z z (s j)+𝟙) + -Z z j) + -square (a*Z z (s (s j)) + -𝟙) := by
    obtain ⟨h₁,h₂,h₃⟩ := inputs p c b
    have hl := protected_debit p c b X₁ j h₃
    dsimp only at hl
    rw [h₁,h₂,neg_neg] at hl
    exact hl

theorem second_value : f X₂ = -(a*(𝟙+w)+w*w) := by
    have h := (three_taps p c b X₁ o).2.1
    have g := second_inlet_record p c b (s o)
    rw [TreeN.add_zero] at h
    rw [TreeN.add_succ,TreeN.add_zero] at g
    exact h.symm.trans (g.trans (second_fresh_value p c b))

theorem third_value : f X₃ = w*(w*w) := by
    obtain ⟨_,hi,hz⟩ := inputs p c b
    have hu : LoadedContact.pilot p c X₂*I X₂ = -𝟙 := by
        rw [hi,next_pilot,next_pilot,(start_reads p c b).2.2.1,one_mul]
    have hk : K (C X₂) = -q := (contact_minus p c X₂ hu).2.trans
        (congrArg (fun r : F => -r) (two_inlet_ready p c b).1)
    have h := after p c b X₂ hz
    rw [hk,mul_neg,hi,neg_neg,second_value] at h
    have hq : w = 𝟙+ -(a*a) := by rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    have he : t*(-(a*(𝟙+w)+w*w)+𝟙) = -w+w*(w*w) := by
        rw [hq]
        let u := PE.var o
        let v := PE.one + -(u*u)
        exact fast_sound (lookup [a]) (show fastCheck
            (u*(PE.one+u)*(-(u*(PE.one+v)+v*v)+PE.one)) (-v+v*(v*v)) = true from by decide +kernel)
    rw [he,add_assoc] at h
    have hj : 𝟘 = w*(w*w)+ -f X₃ := CRing.add_left_cancel ((add_zero (-w)).trans h)
    exact (eq_of_add_neg_eq_zero hj.symm).symm

theorem third_stored (j : TreeN) :
    Z (U X₁ (s (s (s o))+j)) j = w*(w*w) ∧ 𝟘 < Z (U X₁ (s (s (s o))+j)) j := by
    have h := (three_taps p c b X₁ j).2.2.trans (third_value p c b)
    have he := (beta_interval b).1
    exact ⟨h,h.symm ▸ TreeR.mul_pos he (TreeR.mul_pos he he)⟩

theorem quiet_swap (x : V p) (h : I x = 𝟘) :
    B p A (H x) = B p M x ∧ B p M (H x) = B p A x := by
    refine ⟨next_reserve p c b x,?_⟩
    rw [next_donor,Radiative.contact,LoadedContact.control,h,mul_zero,
        ContactTreeN.turn_zero,r174AmbientRotation_one]

theorem after_pair (n : TreeN) :
    let x := U X (s (s (s n)))
    B p A (H (H x)) = B p A x ∧ B p M (H (H x)) = B p M x := by
    have h := quiet_swap p c b _ (inlet_tail p c b n)
    have g := quiet_swap p c b _ (inlet_tail p c b (s n))
    exact ⟨g.1.trans h.2,g.2.trans h.1⟩

theorem response_law (x : V p) (h₁ : I (H x) = 𝟘) (h₂ : I (H (H x)) = 𝟘) :
    a*f x + -I x = t*f (H x) + -f (H (H x)) := by
    have h := after p c b (H x) h₂
    have hc : C (H x) = H x := by
        rw [Radiative.contact,LoadedContact.control,h₁,mul_zero,
            ContactTreeN.turn_zero,r174AmbientRotation_one]
    rw [hc,before,h₁,neg_zero,add_zero] at h
    exact h

def tailRead (n : TreeN) : F := f (U X (s (s (s n))))
local notation "r" => tailRead p c b

theorem oscillator (n : TreeN) :
    a*r n = t*r (s n) + -r (s (s n)) := by
    have h := response_law p c b (U X (s (s (s n)))) (inlet_tail p c b (s n))
        (inlet_tail p c b (s (s n)))
    rw [inlet_tail,neg_zero,add_zero] at h
    exact h

end CNNA.FundedRead
