import Phase3_0123.SideLimitOperator

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "L" => p3dsLayerSum g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "D" => omegaHaarCompletion_difference g
local notation "Z" => omegaHaarCompletion_zero g

theorem p3dv_layer_member (w : List OmegaHaarAnchorIndex) (hw : p3dsLayerDisjoint w)
    (a : OmegaHaarAnchorIndex) (ha : InL a w) (x : H) :
    P a (L w x) = P a x := by
  induction w with
  | nil => exact ha.elim
  | cons d w ih =>
    change P a (omegaHaarCompletion_add g (P d x) (L w x)) = P a x
    rw [omegaHaarCompletion_reminimize_add]
    rcases ha with ha | ha
    · subst d
      rw [omegaHaarCompletion_reminimize_idem, p3ds_head_layer_zero g a w hw.1,
        omegaHaarCompletion_add_zero]
    · have h : R251EdgeDisjoint a d := fun e => (hw.1 a ha e).symm
      rw [omegaHaarCompletion_reminimize_disjoint_zero g a d x h, ih hw.2 ha,
        omegaHaarCompletion_zero_add]

theorem p3dv_layer_value_ext (w : List OmegaHaarAnchorIndex) (x y : H)
    (h : ∀ a, InL a w → P a x = P a y) :
    L w x = L w y := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change omegaHaarCompletion_add g (P d x) (L w x) =
      omegaHaarCompletion_add g (P d y) (L w y)
    rw [h d (Or.inl rfl), ih (fun a ha => h a (Or.inr ha))]

variable (c b : TreeN) (hc : c ≠ TreeN.zero)
local notation "C" => p3iwSideCuts c b hc
local notation "F" => p3duSideLayer g c b hc

theorem p3dv_side_member (n : TreeN) (a : OmegaHaarAnchorIndex) (ha : InL a (C n))
    (x : H) : P a (F x) = P a x := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [← omegaHaarCompletion_reminimize_selfAdjoint g a y (F x),
      ← omegaHaarCompletion_reminimize_selfAdjoint g a y x]
  apply p3g_pair_eventually_constant g (fun m => L (C m) x) (F x) (P a y)
    (p3du_side_converges g c b hc x) _ n
  intro m hm
  rw [omegaHaarCompletion_reminimize_selfAdjoint g a y (L (C m) x),
    p3dv_layer_member g (C m) (p3du_side_cuts_disjoint c b hc m) a
      (p3iw_side_cuts_include c b hc n m hm a ha) x,
    ← omegaHaarCompletion_reminimize_selfAdjoint g a y x]

theorem p3dv_side_stage (n : TreeN) (x : H) : L (C n) (F x) = L (C n) x :=
  p3dv_layer_value_ext g (C n) (F x) x (fun a ha => p3dv_side_member g c b hc n a ha x)

theorem p3dv_side_idem (x : H) : F (F x) = F x := by
  apply omegaHaarCompletion_limit_unique g (fun n => L (C n) x)
  · have h := p3du_side_converges g c b hc (F x)
    rw [show (fun n => L (C n) (F x)) = (fun n => L (C n) x) from funext (fun n => p3dv_side_stage g c b hc n x)] at h
    exact h
  · exact p3du_side_converges g c b hc x

theorem p3dv_side_residual_pair (x y : H) : B (D x (F x)) (F y) = 𝟘 := by
  apply p3g_pair_eventually_constant g (fun n => L (C n) y) (F y) (D x (F x))
    (p3du_side_converges g c b hc y) 𝟘 TreeN.zero
  intro n _
  rw [omegaHaarCompletion_pair_difference_left,
    ← p3ds_layer_selfAdjoint g (C n) x y, ← p3ds_layer_selfAdjoint g (C n) (F x) y,
    p3dv_side_stage, add_neg_cancel]

theorem p3dv_side_selfAdjoint : R165SelfAdjoint g F := by
  intro x y
  have hx := p3dv_side_residual_pair g c b hc x y
  have hy := p3dv_side_residual_pair g c b hc y x
  rw [omegaHaarCompletion_pair_difference_left] at hx hy
  rw [omegaHaarCompletion_pair_comm g (F x) y]
  exact (CRing.eq_of_add_neg_eq_zero hy).trans
    ((omegaHaarCompletion_pair_comm g (F y) (F x)).trans (CRing.eq_of_add_neg_eq_zero hx).symm)

theorem p3dv_side_named_cutoff (input : OmegaHaarNamedEnergyCauchy g) (k n : TreeN)
    (hn : TreeN.PathLE (p3dtSideModulus g input k) n) :
    r73HaarSqDist g (F (omegaHaarNamedEnergy_class g input)) (L (C n) (omegaHaarNamedEnergy_class g input)) ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  apply p3c_limit_sqdist_bound g (fun m => L (C m) (omegaHaarNamedEnergy_class g input)) _
    (p3du_side_converges g c b hc (omegaHaarNamedEnergy_class g input)) n n
  intro m hm
  exact p3dt_side_ordered_bound g input (C) (p3iw_side_schedule c b hc) k n m hn hm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dv_layer_member
#print axioms LocalStar.Rootless.p3dv_layer_value_ext
#print axioms LocalStar.Rootless.p3dv_side_member
#print axioms LocalStar.Rootless.p3dv_side_stage
#print axioms LocalStar.Rootless.p3dv_side_idem
#print axioms LocalStar.Rootless.p3dv_side_residual_pair
#print axioms LocalStar.Rootless.p3dv_side_selfAdjoint
#print axioms LocalStar.Rootless.p3dv_side_named_cutoff
