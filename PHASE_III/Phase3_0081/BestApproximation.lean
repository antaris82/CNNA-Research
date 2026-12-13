import Phase3_0014.ResidualNorm

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p

private theorem differenceSplit (X P Y : H) :
    omegaHaarCompletion_add p (D X P) (D P Y) = D X Y := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right p Z X P,
    omegaHaarCompletion_pair_difference_right p Z P Y,omegaHaarCompletion_pair_difference_right p Z X Y]
  exact CRing.sub_add_sub _ _ _

theorem p3ce_best_energy (X P Y : H) (h : E (D X P) (D P Y) = 𝟘) :
    E (D X Y) (D X Y) = E (D X P) (D X P) + E (D P Y) (D P Y) := by
  have he := p3n_orthogonal_sum_energy p (D X P) (D P Y)
    ((omegaHaarCompletion_pair_comm p (D P Y) (D X P)).trans h)
  rw [differenceSplit] at he
  exact he

theorem p3ce_best_minimum (X P Y : H) (h : E (D X P) (D P Y) = 𝟘) :
    E (D X P) (D X P) ≤ E (D X Y) (D X Y) := by
  rw [p3ce_best_energy p X P Y h]
  have he := TreeR.add_le_add_left (E (D X P) (D X P)) (omegaHaarCompletion_pair_nonneg p (D P Y))
  rw [add_zero] at he
  exact he

theorem p3ce_best_unique (X P Y : H) (h : E (D X P) (D P Y) = 𝟘)
    (he : E (D X Y) (D X Y) = E (D X P) (D X P)) : Y = P := by
  rw [p3ce_best_energy p X P Y h] at he
  have hz : E (D P Y) (D P Y) = 𝟘 := CRing.add_left_cancel (he.trans (add_zero _).symm)
  exact ((omegaHaarCompletion_difference_zero_iff p P Y).mp ((omegaHaarCompletion_pair_definite p (D P Y)).mp hz)).symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ce_best_energy
#print axioms LocalStar.Rootless.p3ce_best_minimum
#print axioms LocalStar.Rootless.p3ce_best_unique
