import Phase3_0123.SideExhaustion
import Phase3_0123.ScheduleControls
import Phase3_0008.LinearSeries

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero) (c b : TreeN) (hc : c ≠ TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "C" => p3iwSideCuts c b hc
local notation "L" => p3dsLayerSum g
local notation "K" => omegaHaarNamedEnergy_class g

theorem p3du_side_cuts_disjoint (n : TreeN) : p3dsLayerDisjoint (C n) := by
  obtain ⟨v,he,hd,ht⟩ := p3iw_side_schedule c b hc TreeN.zero n (TreeN.zero_le n)
  rw [he]
  change p3dsLayerDisjoint (p3iwSideAnchor c b hc (TreeZ.ofN TreeN.zero) :: v)
  refine And.intro ?_ hd
  intro a ha
  obtain ⟨⟨z,d,hd',w,hr⟩,hb⟩ := ht a ha
  rw [hr] at hb
  change TreeN.PathLT TreeN.zero (TreeZ.absN z) at hb
  apply p3dtHost_side_base_disjoint _ a (TreeZ.ofN TreeN.zero) z c d hc hd' [] w rfl hr
  intro h
  rw [← h,TreeZ.absN_ofN] at hb
  exact TreeN.not_lt_of_le (TreeN.le_refl _) hb

theorem p3du_side_name_cauchy (input : OmegaHaarNamedEnergyCauchy g) :
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyLimit g (p3dsLayerName g input (C n)))
      (p3dtSideModulus g input) := by
  have he : (fun n => omegaHaarNamedEnergyLimit g (p3dsLayerName g input (C n))) =
      fun n => omegaHaarNamedEnergyCompletion_pinned g (L (C n) (K input)) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned g) (p3ds_layer_name_class g input (C n))
  rw [he]
  apply (r73_haarCauchy_iff_sqDist g _ _).mpr
  intro k n m hn hm
  have hs := p3iw_side_schedule c b hc
  rcases TreeN.lt_or_eq_or_gt n m with hlt | heq | hgt
  · rw [p3g_sqdist_symm g]
    exact p3dt_side_ordered_bound g input _ hs k n m hn (TreeN.le_of_lt hlt)
  · subst m
    exact p3dt_side_ordered_bound g input _ hs k n n hn (TreeN.le_refl n)
  · exact p3dt_side_ordered_bound g input _ hs k m n hm (TreeN.le_of_lt hgt)

def p3duSideLimitName (input : OmegaHaarNamedEnergyCauchy g) : OmegaHaarNamedEnergyCauchy g :=
  omegaHaarNamedDiagonal g (fun n => p3dsLayerName g input (C n)) (p3dtSideModulus g input)
    (p3du_side_name_cauchy g c b hc input)

theorem p3du_side_name_converges (input : OmegaHaarNamedEnergyCauchy g) :
    OmegaHaarCompletionConverges g (fun n => L (C n) (K input))
      (K (p3duSideLimitName g c b hc input)) := by
  have he : (fun n => omegaHaarNamedEnergyLimit g (p3dsLayerName g input (C n))) =
      fun n => omegaHaarNamedEnergyCompletion_pinned g (L (C n) (K input)) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned g) (p3ds_layer_name_class g input (C n))
  unfold OmegaHaarCompletionConverges
  rw [← he]
  exact omegaHaarNamedDiagonal_strong g _ _ (p3du_side_name_cauchy g c b hc input)

def p3duSideLayer : H → H :=
  Quotient.lift (fun input : OmegaHaarNamedEnergyCauchy g => K (p3duSideLimitName g c b hc input)) (by
    intro a d h
    have he : K a = K d := Quotient.sound h
    apply omegaHaarCompletion_limit_unique g (fun n => L (C n) (K a))
    · exact p3du_side_name_converges g c b hc a
    · rw [he]
      exact p3du_side_name_converges g c b hc d)

theorem p3du_side_converges (x : H) :
    OmegaHaarCompletionConverges g (fun n => L (C n) x) (p3duSideLayer g c b hc x) := by
  induction x using Quotient.ind with
  | _ input => exact p3du_side_name_converges g c b hc input

theorem p3du_side_add (x y : H) :
    p3duSideLayer g c b hc (omegaHaarCompletion_add g x y) =
      omegaHaarCompletion_add g (p3duSideLayer g c b hc x) (p3duSideLayer g c b hc y) :=
  p3h_limit_add g _ _ _ _ _ _ (p3du_side_converges g c b hc x) (p3du_side_converges g c b hc y)
    (p3du_side_converges g c b hc (omegaHaarCompletion_add g x y))
    (fun n => p3ds_layer_add g (C n) x y)

theorem p3du_side_scale (r : TreeR QStar) (x : H) :
    p3duSideLayer g c b hc (omegaHaarCompletion_scale g r x) =
      omegaHaarCompletion_scale g r (p3duSideLayer g c b hc x) :=
  p3h_limit_scale g r _ _ _ _ (p3du_side_converges g c b hc x)
    (p3du_side_converges g c b hc (omegaHaarCompletion_scale g r x))
    (fun n => r165SelfAdjoint_scale g _ (p3ds_layer_selfAdjoint g (C n)) r x)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3du_side_cuts_disjoint
#print axioms LocalStar.Rootless.p3du_side_name_cauchy
#print axioms LocalStar.Rootless.p3duSideLimitName
#print axioms LocalStar.Rootless.p3du_side_name_converges
#print axioms LocalStar.Rootless.p3duSideLayer
#print axioms LocalStar.Rootless.p3du_side_converges
#print axioms LocalStar.Rootless.p3du_side_add
#print axioms LocalStar.Rootless.p3du_side_scale
