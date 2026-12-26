import Phase3_0266.IntrinsicExecution

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ClosedReturn
open CNNA.SixArm (Site six)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.LoadedContact (pilot same apart slot_orth)

namespace CNNA.IntrinsicContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "two" => (𝟙+𝟙 : F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "P" => L (s (s o))
local notation "J" => ffLateralOut p c.g.second o
local notation "K" => cl104U p c.g.first c.k
local notation "I" => slot p c.toPorts
local notation "H" => ClosedReturn.bank p c.toPorts

theorem general_reads (q : V p) (r u t : F) :
    let x := prepared p c q r u t
    B p (L o) x = r+B p (L o) q ∧ pilot p c x = u+pilot p c q ∧
      I x = t+I q ∧ H x = H q := by
    obtain ⟨hl,hp,hi,hb,_,_⟩ := Radiative.at_slot p c r u t
    simp only [prepared,pilot,slot,ClosedReturn.bank] at hl hp hi hb ⊢
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hl,hp,hi,hb,zero_add]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem prepared_energy (q : V p) (hq : Exterior p c q) (r u t : F) :
    E p (prepared p c q r u t) = r*r+u*u+t*t+E p q := by
    obtain ⟨hl,hp,hi,_⟩ := hq
    have hl' : B p q (L o) = 𝟘 := (omegaHaarCompletion_pair_comm p q (L o)).trans hl
    have hp' : B p q P = 𝟘 := (omegaHaarCompletion_pair_comm p q P).trans hp
    have hi' : B p q J = 𝟘 := (omegaHaarCompletion_pair_comm p q J).trans hi
    have h₀ : B p (L o) P = 𝟘 := apart p c (by decide +kernel)
    have h₁ : B p P (L o) = 𝟘 := apart p c (by decide +kernel)
    have h₂ : B p (L o) J = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans (slot_orth p c o)
    have h₃ : B p P J = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans (slot_orth p c (s (s o)))
    rw [← omegaHaarCompletion_pair_self]
    unfold prepared Radiative.arrived LoadedContact.loaded
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,same,h₀,h₁,h₂,h₃,
      slot_orth,cl104_gVV,hl,hp,hi,hl',hp',hi',mul_zero,mul_one,add_zero,zero_add,
      ]
    rw [omegaHaarCompletion_pair_self]

theorem full_signed_budget (q : V p) (hq : Exterior p c q) (r u t : F) :
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    let z := prepared p c q r u 𝟘
    E p (selectedRankContact p c x) = r*r+u*u+t*t+E p q ∧
    E p (selectedReverse p c y) = r*r+u*u+t*t+E p q ∧
    E p (selectedRankContact p c z) = r*r+u*u+E p q := by
    dsimp only
    rw [(both_orders_same_energy p c _).1,(both_orders_same_energy p c _).2,(both_orders_same_energy p c _).1,
      prepared_energy p c q hq,prepared_energy p c q hq,prepared_energy p c q hq,neg_mul_neg,zero_mul,add_zero]
    exact ⟨rfl,rfl,rfl⟩

def fourthQ : QStar := (𝟙+𝟙)*(𝟙+𝟙)
def recovered (x : V p) : F := ofQ (inv fourthQ) *
    (B p (gatePlus p c) x * B p (gatePlus p c) x +
      -(B p (gateMinus p c) x * B p (gateMinus p c) x))

theorem recover_control (x : V p) : recovered p c x = LoadedContact.control p c x := by
    unfold recovered
    rw [actual_contrast,← mul_assoc]
    have h : ofQ fourthQ = two*two := by unfold fourthQ; rw [ofQ_mul,ofQ_add,ofQ_one]
    have hn : (𝟘 : QStar) < fourthQ := by decide +kernel
    rw [← h,← ofQ_mul,TField.inv_mul_cancel' (LocalStar.ne_zero_of_pos hn),ofQ_one,one_mul]

theorem recovered_rank_execution (x : V p) : rankWord p c (recovered p c x) x = Radiative.contact p c x := by
    rw [recover_control,rank_intertwine,Radiative.contact]

theorem recovered_reverse_execution (x : V p) : reverseRankWord p c (recovered p c x) x = Radiative.undoContact p c x := by
    rw [recover_control,reversed_order_intertwine,Radiative.undoContact]

def spectator (a : F) : V p := S p a (L (s o))

theorem spectator_exterior (a : F) : Exterior p c (spectator p c a) := by
    unfold Exterior spectator
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      apart p c (show o ≠ s o by decide +kernel),apart p c (show s (s o) ≠ s o by decide +kernel),
      slot_orth,Radiative.bank_orth,mul_zero]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem spectator_bank_dark (a : F) : omegaHaarCompletion_reminimize p (bankCut c) (spectator p c a) = Z p := by
    unfold spectator
    rw [omegaHaarCompletion_reminimize_scale]
    have h : omegaHaarCompletion_reminimize p (bankCut c) (L (s o)) = Z p :=
      ff_buffer_read_cross p c.g.first.node c.g.first.arity c.k c.l c.sep (s o)
    rw [h,omegaHaarCompletion_scale_zeroVector]

theorem spectator_energy (a : F) : E p (spectator p c a) = a*a := by
    unfold spectator
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right,same,mul_one]

theorem actual_nonempty (a : F) :
    let q := spectator p six a
    let x := prepared p six q 𝟙 𝟙 𝟙
    ClosedReturn.bank p six.toPorts x = 𝟘 ∧ E p x = 𝟙+𝟙+𝟙+a*a := by
    dsimp only
    constructor
    · exact (prepared_reads p six _ (spectator_exterior p six a) 𝟙 𝟙 𝟙).2.2.2
    · rw [prepared_energy p six _ (spectator_exterior p six a),spectator_energy,one_mul]

end CNNA.IntrinsicContact
