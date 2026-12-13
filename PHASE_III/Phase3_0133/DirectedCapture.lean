import Phase3_0133.ThresholdReach
import Phase3_0133.CaptureKernel
import Phase3_0133.CarrierBank
import TreeNumbers.FoundationsLedger

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "E" => omegaHaarCompletion_energy g
local notation "U" => p3selTransport (-TreeZ.oneZ) g
local notation "B" => omegaHaarCompletion_pair g
local notation "orbit" => p3dotCaptureOrbit g

theorem p3ek_spine_forward_fixed (z : TreeZ) (b : TreeN) (x : H)
    (hx : P ⟨.spine z,b⟩ x = x) : P ⟨.spine (z+TreeZ.oneZ),b⟩ (U x) = U x := by
  have h := p3sel_transport_covariant (-TreeZ.oneZ) g ⟨.spine z,b⟩ x
  rw [hx] at h
  change U x = P ⟨.spine (z + -(-TreeZ.oneZ)),b⟩ (U x) at h
  rw [neg_neg] at h
  exact h.symm

theorem p3ek_spine_retains (z : TreeZ) (b : TreeN) (x : H)
    (hx : P ⟨.spine z,b⟩ x = x) : P ⟨.spine z,b⟩ (U x) = U x := by
  have h := p3ek_spine_forward_fixed g z b x hx
  calc
    _ = P ⟨.spine z,b⟩ (P ⟨.spine (z+TreeZ.oneZ),b⟩ (U x)) := congrArg (P ⟨.spine z,b⟩) h.symm
    _ = _ := (omegaHaarCompletion_reminimize_nested_up g _ _ (p3dz_spine_step_order z b) _).trans h

theorem p3ek_spine_capture_energy (z : TreeZ) (b : TreeN) (x : H)
    (hx : P ⟨.spine z,b⟩ x = x) (n : TreeN) :
    E (P ⟨.spine (z+TreeZ.oneZ),b⟩ (orbit U x (TreeN.succ n))) = E x :=
  p3dot_capture_exact_energy g _ U (p3sel_transport_pair (-TreeZ.oneZ) g)
    (p3ek_spine_retains g (z+TreeZ.oneZ) b) x (p3ek_spine_forward_fixed g z b x hx) n

theorem p3ek_capture_bank_binary_fixed (t : OmegaNode TreeN.zero) (n : TreeN) :
    P ⟨t,TreeN.zero⟩ (p3dotCaptureBank g t n) = p3dotCaptureBank g t n := by
  unfold p3dotCaptureBank
  rw [← omegaHaarCompletion_reminimize_rebase]
  apply congrArg (omegaHaarCompletion_rebase t g)
  exact p3da_binary_mode_fixed t _

theorem p3ek_forward_defect_bank (z : TreeZ) (b : TreeN) (n : TreeN) :
    let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
    let x := p3dotCaptureBank g t n
    E x = 𝟙 ∧ P ⟨.spine z,b⟩ x = x ∧ P ⟨.spine (z+TreeZ.oneZ),b⟩ x = Z := by
  dsimp only
  let hc : TreeN.one ≠ TreeN.zero := TreeN.succ_ne_zero _
  let t : OmegaNode TreeN.zero := .side z TreeN.one hc []
  let x := p3dotCaptureBank g t n
  have hf : P ⟨t,TreeN.zero⟩ x = x := p3ek_capture_bank_binary_fixed g t n
  have hl : TreeN.PathLT TreeN.one (r248Arity b) :=
    TreeN.PathLT.succ_lt UnitChild.only UnitChild.only (TreeN.zero_lt_succ b)
  refine ⟨p3dot_capture_bank_unit g t n,p3ek_threshold_fixed g z z b TreeN.one hc (TreeZ.le_refl z) hl x hf,?_⟩
  apply p3ek_threshold_zero g (z+TreeZ.oneZ) z b TreeN.one hc _ x hf
  intro h
  have hn : TreeZ.NonNeg (z + -(z+TreeZ.oneZ)) := h.1
  rw [CRing.neg_add, ← CSR.add_assoc, CRing.add_neg_cancel, CSR.zero_add] at hn
  exact TreeZ.not_nonNeg_neg_ofN_succ TreeN.zero hn

theorem p3ek_directed_capture (z : TreeZ) (b : TreeN) :
    ∃ x : H, E x = 𝟙 ∧ P ⟨.spine (z+TreeZ.oneZ),b⟩ x = Z ∧
      ∀ n : TreeN, E (P ⟨.spine (z+TreeZ.oneZ),b⟩ (orbit U x (TreeN.succ n))) = 𝟙 := by
  let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
  let x := p3dotCaptureBank g t TreeN.zero
  obtain ⟨he,hf,hz⟩ := p3ek_forward_defect_bank g z b TreeN.zero
  refine ⟨x,he,hz,fun n => ?_⟩
  exact (p3ek_spine_capture_energy g z b x hf n).trans he
end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ek_spine_forward_fixed
#print axioms LocalStar.Rootless.p3ek_spine_retains
#print axioms LocalStar.Rootless.p3ek_spine_capture_energy
#print axioms LocalStar.Rootless.p3ek_capture_bank_binary_fixed
#print axioms LocalStar.Rootless.p3ek_forward_defect_bank
#print axioms LocalStar.Rootless.p3ek_directed_capture
