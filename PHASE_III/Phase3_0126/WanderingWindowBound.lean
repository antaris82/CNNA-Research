import Phase3_0126.SpinChartTransport
import Rootless_Global.G707HaarDirectedResponseConvergence

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "D" => omegaHaarCompletion_difference o
local notation "B" => omegaHaarCompletion_pair o
local notation "E" => omegaHaarCompletion_energy o
local notation "R" => omegaHaarCompletion_residual o
local notation "W" => p3ebIncrement o

theorem p3ed_window_error (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (x : H) :
    E (D x (W a d x)) = E (P a x) + E (R d x) := by
  have hw : P d (W a d x) = W a d x := p3dg_increment_fixed o a d h x
  have hp : P d (D x (W a d x)) = P a x := by
    rw [omegaHaarCompletion_reminimize_difference,hw]
    unfold p3ebIncrement
    apply omegaHaarCompletion_pair_ext o
    intro y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  rw [omegaHaarCompletion_reminimize_pythagoras o d (D x (W a d x)),hp,
    r185Residual_sub_fixed o d x (W a d x) hw]

theorem p3ed_window_certified_upper (x : H) (k : TreeN) :
    ∃ a₀ : OmegaHaarAnchorIndex, ∀ a d,
      OmegaHaarAnchorLE a₀ d → OmegaHaarAnchorLE a d →
      E (D x (W a d x)) ≤ E (P a x) + TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨a₀,h₀⟩ := r185Directed_response_energy o x k
  refine ⟨a₀,?_⟩
  intro a d ha hd
  rw [p3ed_window_error o a d hd]
  exact TreeR.add_le_add (TreeR.le_refl _) (h₀ d ha)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ed_window_error
#print axioms LocalStar.Rootless.p3ed_window_certified_upper
