import Phase3_0133.DirectedCapture

/-!
Host test 3.0133 (Claude): the backward transport U* = T_(+1) does NOT retain.
The forward-defect bank state x (unit, inside the spine sector at z, invisible to
the sector at z+1) leaves the spine sector at z after one backward step:
P_(spine z, b) (U* x) = 0.  Together with p3ek_directed_capture this is the
kernel form of the forward/backward asymmetry of the existing global transport.
Reuses p3sel_transport_covariant, p3ek_capture_bank_binary_fixed, p3ek_threshold_zero.
-/

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "Ub" => p3selTransport TreeZ.oneZ g

theorem p3ekHost_backward_exit (z : TreeZ) (b n : TreeN) :
    let hc : TreeN.one ≠ TreeN.zero := TreeN.succ_ne_zero _
    let x := p3dotCaptureBank g (.side z TreeN.one hc []) n
    P ⟨.spine z,b⟩ (Ub x) = Z := by
  intro hc x
  have hf : P ⟨.side z TreeN.one hc [],TreeN.zero⟩ x = x :=
    p3ek_capture_bank_binary_fixed g _ n
  have hcov := p3sel_transport_covariant TreeZ.oneZ g ⟨.side z TreeN.one hc [],TreeN.zero⟩ x
  rw [hf] at hcov
  have hf' : P ⟨.side (z + -TreeZ.oneZ) TreeN.one hc [],TreeN.zero⟩ (Ub x) = Ub x := hcov.symm
  apply p3ek_threshold_zero g z (z + -TreeZ.oneZ) b TreeN.one hc _ (Ub x) hf'
  intro h
  have hn : TreeZ.NonNeg ((z + -TreeZ.oneZ) + -z) := h.1
  rw [CSR.add_comm z, CSR.add_assoc, CRing.add_neg_cancel, CSR.add_zero] at hn
  exact TreeZ.not_nonNeg_neg_ofN_succ TreeN.zero hn


theorem p3ekHost_backward_exit_unit (z : TreeZ) (b n : TreeN) :
    let hc : TreeN.one ≠ TreeN.zero := TreeN.succ_ne_zero _
    let x := p3dotCaptureBank g (.side z TreeN.one hc []) n
    omegaHaarCompletion_energy g (Ub x) = 𝟙 ∧ P ⟨.spine z,b⟩ (Ub x) = Z := by
  intro hc x
  refine ⟨?_,p3ekHost_backward_exit g z b n⟩
  rw [← omegaHaarCompletion_pair_self,p3sel_transport_pair,omegaHaarCompletion_pair_self]
  exact p3dot_capture_bank_unit g _ n

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ekHost_backward_exit
#print axioms LocalStar.Rootless.p3ekHost_backward_exit_unit
