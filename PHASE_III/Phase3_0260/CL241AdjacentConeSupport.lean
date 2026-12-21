import Phase3_0260.CL241AdjacentOrbitPlane

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentConeSupport
open Energy SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => r164EdgeCoord

theorem projectionZeroOfCutCoordinates (p : N) (a : OmegaHaarAnchorIndex) (X : H p)
    (hX : ∀ f n, InL f (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n) → C p X f = 𝟘) :
    P p a X = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right]
  apply p3ck_disjoint_coordinate_pair p _ _ (p,TreeN.zero)
  intro f
  let n := TreeN.succ (Word.depth (omegaModeRelativeWord a.root f.1))
  let L := omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n
  cases h : memB f L with
  | true => exact Or.inr (hX f n ((memB_iff f L).mp h))
  | false =>
    apply Or.inl
    rw [r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero p a Y f (fun m hm =>
      (memB_false_iff f L).mp h (p3cf_cut_canonical_bound a.root a.b f m hm))

theorem turnFixesComplementOfCone (u : N) (k d : TreeN) (X : H u)
    (hX : ∀ f : OmegaOrientedEdge TreeN.zero, OmegaInCone TreeN.zero u f.1 → C u X f = 𝟘) :
    StarCompression.turn u k d X = X := by
  have hp : P u (r249Base u k) X = Z u := by
    apply projectionZeroOfCutCoordinates
    intro f n h
    exact hX f (r227_cut_parent_in_cone _ _ n _ h)
  have hc (i : J k) : P u (StarCompression.cut u k d i) X = Z u := by
    apply projectionZeroOfCutCoordinates
    intro f n h
    apply hX
    obtain ⟨w,hw⟩ := r227_cut_parent_in_cone _ _ n _ h
    refine ⟨w ++ [i.idx], ?_⟩
    rw [omega_descend_append_one]
    exact hw
  have hf : StarCompression.star u k d X = Z u := by
    apply omegaHaarCompletion_pair_ext u
    intro Y
    unfold StarCompression.star StarCompression.family
    rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_zero_right]
    apply sumRL_eq_zero
    intro i _
    rw [hc,omegaHaarCompletion_pair_zero_right,mul_zero]
  apply omegaHaarCompletion_pair_ext u
  intro Y
  unfold StarCompression.turn
  rw [hf,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_pair_reflection_right,
    omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_zero,hp,
    (omegaHaarCompletion_difference_zero_iff u _ _).mpr rfl]
  simp only [omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,omegaHaarCompletion_pair_difference_right,neg_neg]

end LocalStar.Rootless.AdjacentConeSupport
