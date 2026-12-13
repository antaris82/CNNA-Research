import Phase3_0041.IntrinsicPhase

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "δ" => r73HaarSqDist o

theorem p3ar_sqdist_translate (A B C : V) : δ (R (A₊ A B)) (R (A₊ A C)) = δ (R B) (R C) := by
  rw [p3h_pair_realize_add,p3h_pair_realize_add]
  unfold r73HaarSqDist
  have he : omegaHaarCompletion_difference o (omegaHaarCompletion_add o (R A) (R B))
      (omegaHaarCompletion_add o (R A) (R C)) = omegaHaarCompletion_difference o (R B) (R C) := by
    apply omegaHaarCompletion_pair_ext o
    intro Z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_right,CRing.add_sub_add_left]
  rw [he]

theorem p3ar_unit_separation (i j : TreeN) (hij : i ≠ j) : δ (R (u i)) (R (u j)) = 𝟙+𝟙 := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  simp only [p3i_pair_unit_realize,p3f_unit_increment_self o b x ρ i,
    p3f_unit_increment_self o b x ρ j,p3f_unit_increment_pair_distinct o b (x::ρ) i j hij,
    p3f_unit_increment_pair_distinct o b (x::ρ) j i (fun h => hij h.symm),neg_zero,add_zero,zero_add,neg_neg]

theorem p3ar_perturbation_separation (A : V) (r : TreeR QStar) (i j : TreeN) (hij : i ≠ j) :
    δ (R (A₊ A (Aₛ r (u i)))) (R (A₊ A (Aₛ r (u j)))) = (r*r)*(𝟙+𝟙) := by
  rw [p3ar_sqdist_translate,p3h_pair_realize_scale,p3h_pair_realize_scale,p3h_sqdist_scale,p3ar_unit_separation o b x ρ i j hij]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ar_sqdist_translate
#print axioms LocalStar.Rootless.p3ar_unit_separation
#print axioms LocalStar.Rootless.p3ar_perturbation_separation
