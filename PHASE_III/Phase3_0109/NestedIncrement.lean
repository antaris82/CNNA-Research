import Phase3_0001.MultiPair
import Phase3_0108.ProfileGram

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

theorem p3dg_increment_killed (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (X : H) :
    P a (D (P d X) (P a X)) = Z := by
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_down o a d h,
    omegaHaarCompletion_reminimize_idem]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem p3dg_increment_fixed (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (X : H) :
    P d (D (P d X) (P a X)) = D (P d X) (P a X) := by
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_nested_up o a d h]

theorem p3dg_increment_orthogonal (a d f g : OmegaHaarAnchorIndex)
    (had : OmegaHaarAnchorLE a d) (hdf : OmegaHaarAnchorLE d f) (hfg : OmegaHaarAnchorLE f g)
    (X Y : H) : B (D (P d X) (P a X)) (D (P g Y) (P f Y)) = 𝟘 := by
  have hz : P d (D (P g Y) (P f Y)) = Z := by
    rw [omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_nested_down o d g (omegaHaarAnchorLE_trans d f g hdf hfg),
      omegaHaarCompletion_reminimize_nested_down o d f hdf]
    exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl
  calc
    _ = B (P d (D (P d X) (P a X))) (D (P g Y) (P f Y)) := by
      rw [p3dg_increment_fixed o a d had]
    _ = _ := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint, hz,omegaHaarCompletion_pair_zero_right]

theorem p3dg_nested_residual_pair (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE d a) (X Y : H) :
    B (D X (P a X)) (D Y (P d Y)) = B X Y + - B (P a X) Y := by
  have hz : P d (D X (P a X)) = Z := by
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_down o d a h]
    exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl
  rw [omegaHaarCompletion_pair_difference_right,
    ← omegaHaarCompletion_reminimize_selfAdjoint o d (D X (P a X)) Y,
    hz,omegaHaarCompletion_pair_zero_left,neg_zero,add_zero,omegaHaarCompletion_pair_difference_left]

theorem p3dg_profile_residual_reduction (b f : TreeN) (h : TreeN.PathLE b f)
    (w t : R248Word b) (c : Child (r248Arity b)) (a d : OmegaHaarAnchorIndex)
    (hn : OmegaHaarAnchorLE d a) :
    B (D (r249Profile o b f h (c::w)) (P a (r249Profile o b f h (c::w))))
      (D (r249Profile o b f h (appL t (c::w))) (P d (r249Profile o b f h (appL t (c::w))))) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth t)) * TreeR.ofQ (r248CEnergy b f) +
        - B (P a (r249Profile o b f h (c::w))) (r249Profile o b f h (appL t (c::w))) := by
  rw [p3dg_nested_residual_pair o a d hn,p3df_profile_pair_descendant o b f h w t c]

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dg_increment_killed
#print axioms LocalStar.Rootless.p3dg_increment_fixed
#print axioms LocalStar.Rootless.p3dg_increment_orthogonal
#print axioms LocalStar.Rootless.p3dg_nested_residual_pair
#print axioms LocalStar.Rootless.p3dg_profile_residual_reduction
