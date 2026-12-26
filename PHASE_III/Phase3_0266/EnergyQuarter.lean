import Phase3_0266.EnergyFiber

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.RadiativeEnergy
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "a" => L o
local notation "k" => cl104U p c.g.first c.k
local notation "u" => LoadedContact.pilot p c
local notation "i" => slot p c.toPorts
local notation "G" => DonorReload.next p c b
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem frozen_quarter (r t : F) :
    frozen p c b 𝟙 (plane p c r t) = post p c b (plane p c (-t) r) := by
    unfold frozen plane
    rw [CNNA.ContactTreeN.turn_one,r174AmbientRotation_onFrame p _ _ (Radiative.frame p c),
        r173RotationAction,(r174Frame_coord p _ _ (Radiative.frame p c) r t).1,
        (r174Frame_coord p _ _ (Radiative.frame p c) r t).2]
    simp only [CNNA.OmegaCellTreeN.quarter,zero_mul,one_mul,zero_add,add_zero]

theorem quarter (Q : V p → F) (x₀ x₁ : V p)
    (h₀ : LoadedContact.control p c x₀ = 𝟘)
    (h₁ : LoadedContact.control p c x₁ = 𝟙)
    (hc : ∀ x v, centered p Q x v)
    (h : ∀ x, Q (G x) = Q x)
    (r t : F) : Q (plane p c (-t) r) = Q (plane p c r t) := by
    have test (x : V p) (r t : F) :
        Q (frozen p c b (LoadedContact.control p c x) (plane p c r t)) = Q (plane p c r t) :=
        fiber_energy p c b Q x _ (plane_pilot p c r t) (plane_slot p c r t)
            (hc _ _) (hc _ _) (h _) (h _) (h _)
    have hzero := test x₀ (-t) r
    have hone := test x₁ r t
    rw [h₀,frozen_zero] at hzero
    rw [h₁,frozen_quarter] at hone
    exact hzero.symm.trans hone

theorem actual_controls : ∃ x₀ x₁ : V p,
    LoadedContact.control p c x₀ = 𝟘 ∧ LoadedContact.control p c x₁ = 𝟙 := by
    refine ⟨prepared p c 𝟙 𝟙 𝟙 𝟘 𝟘,prepared p c 𝟙 𝟙 𝟙 𝟙 𝟘,?_,?_⟩
    · obtain ⟨_,_,hu,hi,_,_,_,_⟩ := prepared_reads p c 𝟙 𝟙 𝟙 𝟘 𝟘
      unfold LoadedContact.control
      rw [hu,hi,mul_zero]
    · obtain ⟨_,_,hu,hi,_,_,_,_⟩ := prepared_reads p c 𝟙 𝟙 𝟙 𝟙 𝟘
      unfold LoadedContact.control
      rw [hu,hi,one_mul]

theorem actual_quarter (Q : V p → F)
    (hc : ∀ x v, centered p Q x v)
    (h : ∀ x, Q (G x) = Q x) (r t : F) :
    Q (plane p c (-t) r) = Q (plane p c r t) := by
    obtain ⟨x₀,x₁,h₀,h₁⟩ := actual_controls p c
    exact quarter p c b Q x₀ x₁ h₀ h₁ hc h r t

theorem equal_plane_weights (Q : V p → F)
    (hc : ∀ x v, centered p Q x v)
    (h : ∀ x, Q (G x) = Q x) : Q a = Q k := by
    have ht := actual_quarter p c b Q hc h 𝟙 𝟘
    rw [neg_zero,plane,r169Frame_second,plane,r169Frame_first] at ht
    exact ht.symm

theorem equal_diagonals (Q : V p → F)
    (hc : ∀ x v, centered p Q x v)
    (h : ∀ x, Q (G x) = Q x)
    (he : ∀ x, Q (S p (-𝟙) x) = Q x) :
    Q (A p a k) = Q (A p a (S p (-𝟙) k)) := by
    have ht := actual_quarter p c b Q hc h 𝟙 𝟙
    unfold plane r169Frame at ht
    simp only [omegaHaarCompletion_scale_one] at ht
    have hneg : S p (-𝟙) (A p (S p (-𝟙) a) k) = A p a (S p (-𝟙) k) := by
        rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,neg_mul_neg,one_mul,omegaHaarCompletion_scale_one]
    rw [← hneg,he]
    exact ht.symm

end CNNA.RadiativeEnergy
