import Phase3_0104.RecordReturn
import Phase3_0104.BinaryAtoms
import Phase3_0133.DirectedCapture

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "E" => omegaHaarCompletion_energy g
local notation "Z" => omegaHaarCompletion_zero g
local notation "U" => p3selTransport (-TreeZ.oneZ) g

theorem p3eqHost_capture_without_W (z : TreeZ) (b : TreeN) :
    let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
    let x := p3daBinaryMode t []
    let v := omegaHaarCompletion_rebase t g x
    P ⟨.spine (z+TreeZ.oneZ),b⟩ v = Z ∧
      ∀ n : TreeN, E (P ⟨.spine (z+TreeZ.oneZ),b⟩ (p3dotCaptureOrbit g U v (TreeN.succ n))) = 𝟙 := by
  intro t x v
  have hv : P ⟨t,TreeN.zero⟩ v = v := by
    change P ⟨t,TreeN.zero⟩ (omegaHaarCompletion_rebase t g x) = _
    rw [← omegaHaarCompletion_reminimize_rebase]
    exact congrArg (omegaHaarCompletion_rebase t g) (p3da_binary_mode_fixed t [])
  have hu : E v = 𝟙 := by
    change E (omegaHaarCompletion_rebase t g x) = _
    rw [omegaHaarCompletion_energy_rebase, ← omegaHaarCompletion_pair_self]
    exact p3da_binary_mode_unit t []
  have hl : TreeN.PathLT TreeN.one (r248Arity b) :=
    TreeN.PathLT.succ_lt UnitChild.only UnitChild.only (TreeN.zero_lt_succ b)
  have hf : P ⟨.spine z,b⟩ v = v :=
    p3ek_threshold_fixed g z z b TreeN.one (TreeN.succ_ne_zero _) (TreeZ.le_refl z) hl v hv
  refine ⟨?_,fun n => (p3ek_spine_capture_energy g z b v hf n).trans hu⟩
  apply p3ek_threshold_zero g (z+TreeZ.oneZ) z b TreeN.one (TreeN.succ_ne_zero _) _ v hv
  intro h
  have hn : TreeZ.NonNeg (z + -(z+TreeZ.oneZ)) := h.1
  rw [CRing.neg_add, ← CSR.add_assoc, CRing.add_neg_cancel, CSR.zero_add] at hn
  exact TreeZ.not_nonNeg_neg_ofN_succ TreeN.zero hn

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eqHost_capture_without_W
