import Bridge.InverseHaar.OmegaRealLevelPort
import Bridge.InverseHaar.OmegaRealGraphCore
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealExamples.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealExamples.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped InnerProductSpace

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless

theorem p96_real_core_energy_pair (b : TreeN) (p r : p96Core b) :
    ⟪p96RealMeanFreeEmbed _ (p96CoreEnergy b p),p96RealMeanFreeEmbed _ r⟫_ℝ =
      rationalValue (omegaHaarFiniteEnergyPair p.val r.val) :=
  p96_real_meanFree_embed_inner _ (TOField.natCast_pos (TreeN.zero_lt_succ _)) _ _

example (i : Mode (count (p96Q TreeN.zero))) (h : i.1 = 0) :
    p96Inverse TreeN.zero (p96GradedBasis TreeN.zero i) = p96GradedBasis TreeN.zero i := by
  rw [p96_grade_inverse_eigen,h,inverseValue,eig,pow_zero,mul_one]
  change ((2 : ℝ) - 1)⁻¹ • _ = _
  rw [show (2 : ℝ) - 1 = 1 by norm_num,inv_one,one_smul]

example (i : Mode (count (p96Q (TreeN.succ TreeN.zero)))) (h : i.1 = 1) :
    p96Inverse (TreeN.succ TreeN.zero) (p96GradedBasis (TreeN.succ TreeN.zero) i) =
      (1 / 6 : ℝ) • p96GradedBasis (TreeN.succ TreeN.zero) i := by
  rw [p96_grade_inverse_eigen,h,inverseValue,eig,pow_one]
  change (((3 : ℝ) - 1) * 3)⁻¹ • _ = _
  norm_num

end CNNAComparison.InverseHaar
