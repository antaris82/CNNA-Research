import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r187OuterSkew (p : OmegaNode TreeN.zero) (u v : OmegaHaarNamedEnergyCompletion p) : R165Endo p :=
  fun x => omegaHaarCompletion_difference p (r184Outer p u v x) (r184Outer p v u x)

theorem r187OuterSkew_range (p : OmegaNode TreeN.zero) (u v x : OmegaHaarNamedEnergyCompletion p) :
    ∃ a b : TreeR QStar, r187OuterSkew p u v x =
      omegaHaarCompletion_add p (omegaHaarCompletion_scale p a u) (omegaHaarCompletion_scale p b v) := by
  refine ⟨omegaHaarCompletion_pair p v x,-omegaHaarCompletion_pair p u x,?_⟩
  unfold r187OuterSkew r184Outer omegaHaarCompletion_difference
  apply omegaHaarCompletion_pair_ext p
  intro C
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_scale_right,neg_mul]

theorem r187OuterSkew_skew (p : OmegaNode TreeN.zero) (u v x y : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r187OuterSkew p u v x) y = -omegaHaarCompletion_pair p x (r187OuterSkew p u v y) := by
  unfold r187OuterSkew
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    r184Outer_adjoint p u v x y,r184Outer_adjoint p v u x y,neg_add,neg_neg,add_comm]

theorem r187Commutator_outer_factor (p : OmegaNode TreeN.zero) (a d c : OmegaHaarAnchorIndex)
    (u v : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ x, omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d x) =
      omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p c x) (r184Outer p u v x)) :
    ∀ x, omegaHaarCompletion_commutator p a d x = r187OuterSkew p u v x := by
  have hrev (x : OmegaHaarNamedEnergyCompletion p) :
      omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a x) =
        omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p c x) (r184Outer p v u x) := by
    apply omegaHaarCompletion_pair_ext p
    intro y
    calc
      omegaHaarCompletion_pair p y (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a x)) =
          omegaHaarCompletion_pair p x (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d y)) := by
        rw [omegaHaarCompletion_pair_comm p y _,omegaHaarCompletion_pair_projectorProduct_reverse p d a x y]
      _ = omegaHaarCompletion_pair p x (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p c y) (r184Outer p u v y)) := by rw [h y]
      _ = omegaHaarCompletion_pair p (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p c x) (r184Outer p v u x)) y := by
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_reminimize_selfAdjoint p c x y,r184Outer_adjoint p v u x y]
      _ = _ := omegaHaarCompletion_pair_comm p _ y
  intro x
  unfold omegaHaarCompletion_commutator r187OuterSkew
  rw [h x,hrev x]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_right]
  exact CRing.add_sub_add_left _ _ _

end Rootless
end LocalStar
