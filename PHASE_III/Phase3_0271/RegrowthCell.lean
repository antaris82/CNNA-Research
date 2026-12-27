import Phase3_0271.DotPartialLamp
import Phase3_0271.TrackingScalar

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.DotActiveDetector
namespace CNNA.PaperERegeneration
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Pr" => omegaHaarCompletion_reminimize
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "J" => c109Half

variable (p : N) (g : FFLateralSite)

def renew (κ : F) (v : H p) := contact p g κ (lamp p g v) v

def orbit (κ : F) (v : H p) : TreeN → H p
  | [] => v
  | _::n => renew p g κ (orbit κ v n)

def Live (v : H p) := Span p g True v ∧ E p v = 𝟙 + 𝟙

theorem ready_live : Live p g (Ready p g) := ⟨.ready trivial,ready_energy p g⟩

theorem renew_cost (κ : F) (v : H p) : E p (renew p g κ v) = E p v := by
    rw [renew,← omegaHaarCompletion_pair_self,contact_pair,omegaHaarCompletion_pair_self]

theorem live_contact (κ x : F) {v : H p} (h : Live p g v) :
    Live p g (contact p g κ x v) := by
    refine ⟨contact_span p g κ x h.1 (fun _ => Or.inl trivial),?_⟩
    rw [← omegaHaarCompletion_pair_self,contact_pair,omegaHaarCompletion_pair_self,h.2]

theorem live_orbit (κ : F) {v : H p} (h : Live p g v) (n : TreeN) :
    Live p g (orbit p g κ v n) := by
    induction n with
    | nil => exact h
    | cons i n ih =>
        cases i
        exact live_contact p g κ _ ih

theorem renew_dark (κ : F) : renew p g κ (Ready p g) = Ready p g := by
    rw [renew,lamp_ready]
    exact contact_ready p g _ _ (by rw [mul_zero]; exact TreeR.le_refl _)

theorem renew_stored (κ : F) {v : H p} (h : Stored p g v) :
    renew p g κ v = Roll p g v := by
    suffices ∀ x : F, contact p g κ x v = Roll p g v from this _
    intro x
    induction h with
    | ready f => exact False.elim f
    | old n => rw [contact_old,ff_drp_phase_release_round_old]
    | add _ _ h₁ h₂ => rw [contact_add,round_add,h₁,h₂]
    | scale _ _ hv => rw [contact_scale,round_scale,hv]

theorem as_split {v : H p} (h : Span p g True v) :
    ∃ (a : F) (w : H p), Stored p g w ∧ v = A p (S p a (Ready p g)) w := by
    induction h with
    | ready _ =>
        refine ⟨𝟙,S p 𝟘 (Rec p g (s o)),.scale _ (.old o),?_⟩
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_add_zero]
    | old n =>
        refine ⟨𝟘,Rec p g (s n),.old n,?_⟩
        rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    | add _ _ h₁ h₂ =>
        obtain ⟨a,w,hw,e⟩ := h₁
        obtain ⟨b,z,hz,f⟩ := h₂
        refine ⟨a+b,A p w z,.add hw hz,?_⟩
        rw [e,f,omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_add_assoc,
            omegaHaarCompletion_add_assoc,← omegaHaarCompletion_add_assoc p w,
            omegaHaarCompletion_add_comm p w,omegaHaarCompletion_add_assoc]
    | scale r _ hv =>
        obtain ⟨a,w,hw,e⟩ := hv
        refine ⟨r*a,S p r w,.scale _ hw,?_⟩
        rw [e,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]

theorem split_balance {v w : H p} (h : E p v = 𝟙+𝟙) (a : F)
    (hw : Stored p g w) (e : v = A p (S p a (Ready p g)) w) :
    lamp p g v + a*a = 𝟙 := by
    have hz : Pr p (lampCut g) (Ready p g) = omegaHaarCompletion_zero p :=
      (ff_drp_phase_release_initial_dark p g).1
    have hw' : B p w (Ready p g) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,stored_orthogonal p g hw]
    rw [e,lamp,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        hz,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    rw [e,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ready_norm,stored_orthogonal p g hw,hw',mul_zero,add_zero,zero_add,
        stored_pair p g hw hw,lampPair,omegaHaarCompletion_pair_self] at h
    have t := congrArg (fun z : F => z * J) h
    rw [right_distrib, mul_assoc a, mul_assoc a, right_distrib 𝟙 𝟙 J,one_mul,
        c109_half_double,mul_one,right_distrib,← left_distrib,c109_half_double,mul_one,
        add_comm] at t
    exact t

theorem lamp_bounds {v : H p} (h : Live p g v) : 𝟘 ≤ lamp p g v ∧ lamp p g v ≤ 𝟙 := by
    obtain ⟨a,w,hw,e⟩ := as_split p g h.1
    refine ⟨omegaHaarCompletion_energy_nonneg p _,?_⟩
    have t := TreeR.add_le_add_left (lamp p g v) (omegaReal_square_nonneg a)
    rwa [add_zero,split_balance p g h.2 a hw e] at t

theorem contact_balance (k x : F) {v : H p} (h : Live p g v) :
    lamp p g (contact p g k x v) =
    lamp p g v + (𝟙 + -lamp p g v) * yield (k*x) := by
    obtain ⟨a,w,hw,e⟩ := as_split p g h.1
    have h₀ := split_balance p g h.2 a hw e
    have hc : Stored p g (contact p g k x w) := contact_span p g k x hw False.elim
    have h₁ := split_balance p g (live_contact p g k x h).2 (a * reserve (k*x))
        (.add (.scale (a*amplitude (k*x)) (.old o)) hc) (by
            rw [e,contact_add,contact_scale,contact_form,omegaHaarCompletion_scale_add,
                omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
                omegaHaarCompletion_add_assoc])
    have h₂ : yield (k*x) + reserve (k*x) * reserve (k*x) = 𝟙 := fraction_complement _
    have h₃ : 𝟙 + -lamp p g v = a*a := by
        rw [← h₀,add_right_comm,add_neg_cancel,zero_add]
    rw [h₃]
    have t := congrArg (fun z : F => z + -((a*reserve (k*x))*(a*reserve (k*x)))) h₁
    rw [add_assoc,add_neg_cancel,add_zero,mul_mul_mul_comm] at t
    rw [t,← h₀,add_assoc]
    have u := congrArg (fun z : F => a*a*z) h₂
    rw [left_distrib,mul_one] at u
    have q := congrArg (fun z : F => z + -((a*a)*(reserve (k*x)*reserve (k*x)))) u
    rw [add_assoc,add_neg_cancel,add_zero] at q
    rw [q]

end CNNA.PaperERegeneration
