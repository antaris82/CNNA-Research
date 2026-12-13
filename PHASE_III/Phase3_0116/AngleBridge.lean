import Phase3_0111.RankTransport
import Phase3_0115.ResidualCoherence
import Phase3_0105.Trace

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "B" => omegaHaarCompletion_pair g
local notation "Z" => omegaHaarCompletion_zero g
local notation "D" => omegaHaarCompletion_difference g

theorem p3dn_deep_same_path_nested (b d f : TreeN) (h : TreeN.PathLE d f) (w : R248Word b) :
    OmegaHaarAnchorLE (r249Deep g b d w) (r249Deep g b f w) :=
  ⟨h,OmegaSelectedWordReach.origin⟩

theorem p3dn_profile_residual_transverse (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) :
    D (r249Profile g b d h [c]) (P (r249Base g b) (r249Profile g b d h [c])) =
      omegaHaarAngleTransverse g (r249Deep g b d [c]) (r249CL b d [c]) (r249Eta g b [c]) := by
  have hq : P (r249Deep g b d [c]) (r249Eta g b [c]) = r249Profile g b d h [c] := by
    rw [p3cw_eta_root]
    exact p3di_profile_from_eval g b d h c []
  have hp := omegaHaarAngleMode_product g (r249Base g b) (r249Deep g b d [c])
    (r249CL b d [c]) (r249Eta g b [c]) (r249_eta_angleMode g b d h [c])
  rw [hq] at hp
  unfold omegaHaarAngleTransverse
  rw [hq,hp]

theorem p3dn_residual_at_commutator (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) :
    omegaHaarCompletion_commutator g (r249Base g b) (r249Deep g b d [c]) (r249Eta g b [c]) =
      omegaHaarCompletion_neg g (cnna113ResidualAt g g b d h c) := by
  rw [omegaHaarAngleMode_commutator g _ _ (r249CL b d [c]) _ (r249_eta_angleMode g b d h [c])]
  unfold cnna113ResidualAt
  rw [omegaHaarCompletion_rebase_id,p3dn_profile_residual_transverse g b d h c]

theorem p3dn_commutator_zero_of_orthogonal_image (a d : OmegaHaarAnchorIndex) (x : H)
    (hx : ∀ y : H, B x (omegaHaarCompletion_commutator g a d y) = 𝟘) :
    omegaHaarCompletion_commutator g a d x = Z := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [omegaHaarCompletion_pair_comm g y (omegaHaarCompletion_commutator g a d x),
    omegaHaarCompletion_commutator_skew,hx,neg_zero,omegaHaarCompletion_pair_zero_right]

theorem p3dn_commute_on_orthogonal_carrier (K : H → Prop) (a d : OmegaHaarAnchorIndex)
    (hK : ∀ y : H, K (omegaHaarCompletion_commutator g a d y)) (x : H)
    (hx : ∀ y : H, K y → B x y = 𝟘) : P a (P d x) = P d (P a x) := by
  apply (omegaHaarCompletion_difference_zero_iff g _ _).mp
  exact p3dn_commutator_zero_of_orthogonal_image g a d x (fun y => hx _ (hK y))

theorem p3dn_orthogonal_carrier_preserved (K : H → Prop) (a : OmegaHaarAnchorIndex)
    (hK : ∀ y : H, K y → K (P a y)) (x : H)
    (hx : ∀ y : H, K y → B x y = 𝟘) (y : H) (hy : K y) : B (P a x) y = 𝟘 := by
  rw [omegaHaarCompletion_reminimize_selfAdjoint]
  exact hx _ (hK y hy)

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dn_deep_same_path_nested
#print axioms LocalStar.Rootless.p3dn_profile_residual_transverse
#print axioms LocalStar.Rootless.p3dn_residual_at_commutator
#print axioms LocalStar.Rootless.p3dn_commutator_zero_of_orthogonal_image
#print axioms LocalStar.Rootless.p3dn_commute_on_orthogonal_carrier
#print axioms LocalStar.Rootless.p3dn_orthogonal_carrier_preserved
