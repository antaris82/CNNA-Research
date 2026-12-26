import Phase3_0265.DonorReload

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn recip denominator recip_spec turn_one turn_zero)

namespace CNNA.Radiative.DonorReload

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "Y" => ffLateralOut p c.g.second
local notation "W" => ffLateralIn p c.g.second
local notation "G" => Radiative.step p c b
local notation "T" => SiblingCapture.next p c b
local notation "H" => next p c b
local notation "I" => fresh p c.toPorts
local notation "U" => run p c b
local notation "k" => bank p c.toPorts
local notation "y" => record p c.toPorts
local notation "i" => slot p c.toPorts
local notation "u" => LoadedContact.pilot p c
local notation "a" => cl104A b
local notation "q" => cl104Beta b
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

theorem other_arm (w : Child (r248Arity c.g.first.arity)) (j m : TreeN) (hn : w.idx ≠ c.l.idx) :
    B p (mode p c.g.first w j) (L m) = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity w c.l
        (fun he => hn (congrArg Child.idx he)) j m

theorem swap_bank (x : V p) : k (swap p c x) = k x :=
    swap_untouched p c _ _ (other_arm p c c.k o _ c.sep) (other_arm p c c.k o o c.sep)

theorem swap_record (x : V p) : y (swap p c x) = y x :=
    swap_untouched p c _ _ (other_arm p c c.g.first.out (s o) _ (Ne.symm c.fo))
        (other_arm p c c.g.first.out (s o) o (Ne.symm c.fo))

theorem swap_slot (x : V p) : i (swap p c x) = i x :=
    swap_untouched p c _ _ (other_arm p c c.g.secondOut o _ (Ne.symm c.so))
        (other_arm p c c.g.secondOut o o (Ne.symm c.so))

theorem swap_pilot (x : V p) : u (swap p c x) = u x :=
    swap_untouched p c _ _ (LoadedContact.apart p c (by decide +kernel)) (LoadedContact.apart p c (by decide +kernel))

theorem swap_inlet (x : V p) (j : TreeN) : B p (W j) (swap p c x) = B p (W j) x :=
    swap_untouched p c _ _ (LoadedContact.inlet_orth p c j _) (LoadedContact.inlet_orth p c j o)

theorem next_bank (x : V p) : k (H x) = k (G x) := by
    unfold next
    rw [swap_bank]
    exact (SiblingCapture.next_source_core p c b x).2.1

theorem next_return (x : V p) : y (H x) = y (G x) := by
    unfold next
    rw [swap_record]
    exact (SiblingCapture.next_source_core p c b x).2.2

theorem next_pilot (x : V p) : u (H x) = u x := by
    unfold next
    rw [swap_pilot,SiblingCapture.next_pilot]

theorem next_slot (x : V p) : i (H x) = B p (W o) x := by
    unfold next
    rw [swap_slot,SiblingCapture.next_slot]

theorem next_inlet (x : V p) (j : TreeN) : B p (W j) (H x) = B p (W (s j)) x := by
    unfold next
    rw [swap_inlet,SiblingCapture.next_inlet]

theorem turn_negative_one : turn (-𝟙 : F) = (𝟘,-𝟙) := by
    have hv := recip_spec (-𝟙 : F)
    rw [denominator,neg_mul_neg,one_mul] at hv
    unfold turn
    rw [neg_mul_neg,one_mul,add_neg_cancel,zero_mul,← neg_add,neg_mul,hv]

theorem contact_plus (x : V p) (hc : u x*i x = 𝟙) :
    B p A (Radiative.contact p c x) = -(k x) ∧ k (Radiative.contact p c x) = B p A x := by
    have h := Radiative.read p c x
    rw [LoadedContact.control,hc,turn_one] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change B p A (Radiative.contact p c x) = 𝟘*B p A x + -(𝟙*k x) at h₁
    change k (Radiative.contact p c x) = 𝟙*B p A x+𝟘*k x at h₂
    rw [zero_mul,one_mul,zero_add] at h₁
    rw [one_mul,zero_mul,add_zero] at h₂
    exact ⟨h₁,h₂⟩

theorem contact_minus (x : V p) (hc : u x*i x = -𝟙) :
    B p A (Radiative.contact p c x) = k x ∧ k (Radiative.contact p c x) = -(B p A x) := by
    have h := Radiative.read p c x
    rw [LoadedContact.control,hc,turn_negative_one] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change B p A (Radiative.contact p c x) = 𝟘*B p A x + -((-𝟙)*k x) at h₁
    change k (Radiative.contact p c x) = (-𝟙)*B p A x+𝟘*k x at h₂
    rw [zero_mul,neg_mul,one_mul,neg_neg,zero_add] at h₁
    rw [neg_mul,one_mul,zero_mul,add_zero] at h₂
    exact ⟨h₁,h₂⟩

theorem plus_round (x : V p) (hc : u x*i x = 𝟙) :
    B p M (H x) = -(k x) ∧
    y (H x) = q*B p A x+a*y x ∧
    k (H x) = a*(a*B p A x + -(q*y x)) + -(q*i x) ∧
    I (G x) = q*(a*B p A x + -(q*y x))+a*i x := by
    obtain ⟨hr,hk⟩ := contact_plus p c x hc
    obtain ⟨hy,hi,_⟩ := Radiative.preserve p c x
    have h₁ := round_reads p c.toPorts b (Radiative.contact p c x)
    rw [drive,hk,hy,hi] at h₁
    rw [next_donor,hr,next_return,next_bank]
    exact ⟨rfl,h₁.1,h₁.2.2,h₁.2.1⟩

theorem minus_round (x : V p) (hc : u x*i x = -𝟙) :
    B p M (H x) = k x ∧
    y (H x) = q*(-B p A x)+a*y x ∧
    k (H x) = a*(a*(-B p A x) + -(q*y x)) + -(q*i x) ∧
    I (G x) = q*(a*(-B p A x) + -(q*y x))+a*i x := by
    obtain ⟨hr,hk⟩ := contact_minus p c x hc
    obtain ⟨hy,hi,_⟩ := Radiative.preserve p c x
    have h₁ := round_reads p c.toPorts b (Radiative.contact p c x)
    rw [drive,hk,hy,hi] at h₁
    rw [next_donor,hr,next_return,next_bank]
    exact ⟨rfl,h₁.1,h₁.2.2,h₁.2.1⟩

end CNNA.Radiative.DonorReload
