import Phase3_0134.BackwardExit
import Phase3_0114.StateReduction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "E" => omegaHaarCompletion_energy g
local notation "B" => omegaHaarCompletion_pair g
local notation "U" => p3selTransport (-TreeZ.oneZ) g
local notation "V" => p3selTransport TreeZ.oneZ g
local notation "ω" => r185VectorState g

theorem p3el_defect_orthonormal (z : TreeZ) (b : TreeN) :
    let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
    let f := p3dotCaptureBank g t
    (∀ n, E (f n) = 𝟙 ∧ P ⟨.spine z,b⟩ (f n) = f n ∧
      P ⟨.spine (z+TreeZ.oneZ),b⟩ (f n) = Z) ∧
    (∀ n k, n ≠ k → B (f n) (f k) = 𝟘) := by
  dsimp only
  exact ⟨p3ek_forward_defect_bank g z b, p3dot_capture_bank_orth g _⟩

theorem p3el_transport_state_energy (t : TreeZ) (x : H) :
    E (p3selTransport t g x) = E x := by
  rw [← omegaHaarCompletion_pair_self,p3sel_transport_pair,omegaHaarCompletion_pair_self]

theorem p3el_spine_reduction_nonfactor (z : TreeZ) (b : TreeN) :
    ∃ x y : H, E x = 𝟙 ∧ E y = 𝟙 ∧
      P ⟨.spine (z+TreeZ.oneZ),b⟩ x = Z ∧
      P ⟨.spine (z+TreeZ.oneZ),b⟩ y = Z ∧
      E (P ⟨.spine (z+TreeZ.oneZ),b⟩ (U x)) = 𝟙 ∧
      E (P ⟨.spine (z+TreeZ.oneZ),b⟩ (U y)) = 𝟘 := by
  let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
  let x := p3dotCaptureBank g t TreeN.zero
  let y := V x
  let a : OmegaHaarAnchorIndex := ⟨.spine (z+TreeZ.oneZ),b⟩
  let d : OmegaHaarAnchorIndex := ⟨.spine z,b⟩
  obtain ⟨he,hf,hz⟩ := p3ek_forward_defect_bank g z b TreeN.zero
  have hy : P d y = Z := p3ekHost_backward_exit g z b TreeN.zero
  have hya : P a y = Z := by
    calc
      P a y = P a (P d y) := (omegaHaarCompletion_reminimize_nested_down g a d (p3dz_spine_step_order z b) y).symm
      _ = Z := by rw [hy,omegaHaarCompletion_reminimize_zero]
  have huv : U y = x := p3sel_transport_inverse TreeZ.oneZ g x
  refine ⟨x,y,he,(p3el_transport_state_energy g TreeZ.oneZ x).trans he,hz,hya,?_,?_⟩
  · rw [p3ek_spine_forward_fixed g z b x hf,p3el_transport_state_energy]
    exact he
  · change E (P a (U y)) = 𝟘
    rw [huv,show P a x = Z from hz,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]

theorem p3el_spine_detector_nonfactor (z : TreeZ) (b : TreeN) :
    let a : OmegaHaarAnchorIndex := ⟨.spine (z+TreeZ.oneZ),b⟩
    ∃ x y : H, E x = 𝟙 ∧ E y = 𝟙 ∧ P a x = Z ∧ P a y = Z ∧
      ω (U x) (p3cxResponseLast g a a) = 𝟙 ∧
      ω (U y) (p3cxResponseLast g a a) = 𝟘 := by
  dsimp only
  obtain ⟨x,y,hx,hy,hpx,hpy,hux,huy⟩ := p3el_spine_reduction_nonfactor g z b
  refine ⟨x,y,hx,hy,hpx,hpy,?_,?_⟩
  · rw [p3cx_response_last,omegaHaarCompletion_reminimize_idem]
    exact hux
  · rw [p3cx_response_last,omegaHaarCompletion_reminimize_idem]
    exact huy

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3el_defect_orthonormal
#print axioms LocalStar.Rootless.p3el_transport_state_energy
#print axioms LocalStar.Rootless.p3el_spine_reduction_nonfactor
#print axioms LocalStar.Rootless.p3el_spine_detector_nonfactor
