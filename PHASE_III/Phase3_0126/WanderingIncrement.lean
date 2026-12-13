import Phase3_0109.NestedIncrement
import Phase3_0119.SelectionTransport
import Phase3_0124.RecordMonotonicity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "D" => omegaHaarCompletion_difference o
local notation "B" => omegaHaarCompletion_pair o
local notation "Z" => omegaHaarCompletion_zero o

def p3ebIncrement (a d : OmegaHaarAnchorIndex) (x : H) : H := D (P d x) (P a x)

theorem p3eb_increment_idem (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (x : H) :
    p3ebIncrement o a d (p3ebIncrement o a d x) = p3ebIncrement o a d x := by
  change D (P d (p3ebIncrement o a d x)) (P a (p3ebIncrement o a d x)) = _
  rw [show P d (p3ebIncrement o a d x) = p3ebIncrement o a d x from p3dg_increment_fixed o a d h x,
    show P a (p3ebIncrement o a d x) = Z from p3dg_increment_killed o a d h x]
  apply omegaHaarCompletion_pair_ext o
  intro y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3eb_increment_selfAdjoint (a d : OmegaHaarAnchorIndex) : R165SelfAdjoint o (p3ebIncrement o a d) := by
  intro x y
  unfold p3ebIncrement
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

theorem p3eb_increment_fixed_iff (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (x : H) :
    p3ebIncrement o a d x = x ↔ P d x = x ∧ P a x = Z := by
  constructor
  · intro hx
    exact ⟨(congrArg (P d) hx).symm.trans ((p3dg_increment_fixed o a d h x).trans hx),
      (congrArg (P a) hx).symm.trans (p3dg_increment_killed o a d h x)⟩
  · intro hx
    unfold p3ebIncrement
    rw [hx.1,hx.2]
    apply omegaHaarCompletion_pair_ext o
    intro y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3eb_increment_orthogonal (a d f g : OmegaHaarAnchorIndex)
    (had : OmegaHaarAnchorLE a d) (hdf : OmegaHaarAnchorLE d f) (hfg : OmegaHaarAnchorLE f g)
    (x y : H) : B (p3ebIncrement o a d x) (p3ebIncrement o f g y) = 𝟘 :=
  p3dg_increment_orthogonal o a d f g had hdf hfg x y

theorem p3eb_transport_difference (t : TreeZ) (x y : H) :
    p3selTransport t o (D x y) = D (p3selTransport t o x) (p3selTransport t o y) := by
  apply omegaHaarCompletion_pair_ext o
  intro v
  have h := p3sel_transport_pair t o (p3selTransport (-t) o v) (D x y)
  rw [p3sel_transport_right_inverse] at h
  rw [h,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  have hx := p3sel_transport_pair t o (p3selTransport (-t) o v) x
  have hy := p3sel_transport_pair t o (p3selTransport (-t) o v) y
  rw [p3sel_transport_right_inverse] at hx hy
  rw [hx,hy]

theorem p3eb_increment_transport (t : TreeZ) (a d : OmegaHaarAnchorIndex) (x : H) :
    p3selTransport t o (p3ebIncrement o a d x) =
      p3ebIncrement o (r237TranslateAnchor (-t) a) (r237TranslateAnchor (-t) d) (p3selTransport t o x) := by
  unfold p3ebIncrement
  rw [p3eb_transport_difference,p3sel_transport_covariant,p3sel_transport_covariant]

theorem p3eb_spine_increment_idem (z : TreeZ) (b : TreeN) (x : H) :
    p3ebIncrement o ⟨.spine (z + TreeZ.oneZ),b⟩ ⟨.spine z,b⟩
      (p3ebIncrement o ⟨.spine (z + TreeZ.oneZ),b⟩ ⟨.spine z,b⟩ x) =
      p3ebIncrement o ⟨.spine (z + TreeZ.oneZ),b⟩ ⟨.spine z,b⟩ x :=
  p3eb_increment_idem o _ _ (p3dz_spine_step_order z b) x

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ebIncrement
#print axioms LocalStar.Rootless.p3eb_increment_idem
#print axioms LocalStar.Rootless.p3eb_increment_selfAdjoint
#print axioms LocalStar.Rootless.p3eb_increment_fixed_iff
#print axioms LocalStar.Rootless.p3eb_increment_orthogonal
#print axioms LocalStar.Rootless.p3eb_transport_difference
#print axioms LocalStar.Rootless.p3eb_increment_transport
#print axioms LocalStar.Rootless.p3eb_spine_increment_idem
