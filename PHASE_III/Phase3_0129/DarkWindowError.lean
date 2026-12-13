import Phase3_0128.SpineExhaustion



open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero)

theorem p3efHost_dark_unit_energy (e : OmegaOrientedEdge TreeN.zero) :
    omegaHaarCompletion_energy o (r163EdgeUnit o e) = 𝟙 := by
  rw [← omegaHaarCompletion_pair_self,r163EdgeUnit_pair_self]

theorem p3efHost_dark_window_error (b : TreeN) (v : OmegaNode TreeN.zero) (z t : TreeZ) :
    omegaHaarCompletion_energy o
      (omegaHaarCompletion_difference o (r163EdgeUnit o (v,r248Arity b))
        (p3ebIncrement o ⟨.spine z,b⟩ ⟨.spine t,b⟩ (r163EdgeUnit o (v,r248Arity b)))) = 𝟙 := by
  rw [p3ef_fixed_arity_window_dark]
  have hd : omegaHaarCompletion_difference o (r163EdgeUnit o (v,r248Arity b)) (omegaHaarCompletion_zero o) =
      r163EdgeUnit o (v,r248Arity b) := by
    apply omegaHaarCompletion_pair_ext o
    intro y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [hd]
  exact p3efHost_dark_unit_energy o _

theorem p3efHost_dark_ne_zero (b : TreeN) (v : OmegaNode TreeN.zero) :
    r163EdgeUnit o (v,r248Arity b) ≠ omegaHaarCompletion_zero o := by
  intro h
  have h1 := r163EdgeUnit_pair_self o (v,r248Arity b)
  rw [h,omegaHaarCompletion_pair_zero_right] at h1
  have hp : (𝟘 : TreeR QStar) < 𝟙 := TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))
  rw [h1] at hp
  exact TreeR.lt_irrefl _ hp

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3efHost_dark_unit_energy
#print axioms LocalStar.Rootless.p3efHost_dark_window_error
#print axioms LocalStar.Rootless.p3efHost_dark_ne_zero
