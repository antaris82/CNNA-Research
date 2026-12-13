import Rootless_Global.G592HaarEdgeCoordinatePair
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy
local notation "ℋ" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
def collectiveSq (p : OmegaNode TreeN.zero) (u v : ℋ p) : TreeR QStar :=
    E p (D p u v) (D p u v)
theorem collective_sq_expand (p : OmegaNode TreeN.zero) (u v : ℋ p) :
    collectiveSq p u v = (E p u u + -E p u v) + -(E p v u + -E p v v) := by
    unfold collectiveSq
    rw [omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right]
theorem collective_four_pair_sums (p : OmegaNode TreeN.zero)
    (e f : OmegaOrientedEdge TreeN.zero) (h : e ≠ f) :
    let a := r163EdgeUnit p e
    let b := omegaHaarCompletion_neg p a
    let c := r163EdgeUnit p f
    let d := omegaHaarCompletion_neg p c
    let t : TreeR QStar := 𝟙 + 𝟙
    collectiveSq p a b + collectiveSq p c d = (t + t) + (t + t) ∧
    collectiveSq p a c + collectiveSq p b d = t + t ∧
    collectiveSq p a d + collectiveSq p b c = t + t := by
    dsimp only
    have h₀ := r163EdgeUnit_pair_distinct p e f (fun h' => h h'.symm)
    have h₁ := r163EdgeUnit_pair_distinct p f e h
    simp only [collective_sq_expand,omegaHaarCompletion_pair_neg_left,
        omegaHaarCompletion_pair_neg_right,r163EdgeUnit_pair_self,h₀,h₁,
        neg_zero,neg_neg,add_zero,zero_add,neg_add, and_self]
end LocalStar.Rootless
#print axioms LocalStar.Rootless.collective_sq_expand
#print axioms LocalStar.Rootless.collective_four_pair_sums

#print axioms LocalStar.Rootless.collectiveSq
