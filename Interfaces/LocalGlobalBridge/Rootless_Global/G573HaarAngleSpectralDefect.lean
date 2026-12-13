import Rootless_Global.G570HaarAngleEigenplane
import Rootless_Global.G562HaarConcreteNoncommutativity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarAngle_commutator_square_fixed (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (h : omegaHaarCompletion_reminimize p a U = U) :
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d U) =
      omegaHaarCompletion_difference p (omegaHaarAngle p a d (omegaHaarAngle p a d U)) (omegaHaarAngle p a d U) := by
  have he : omegaHaarCompletion_commutator p a d U =
      omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))
        (omegaHaarCompletion_reminimize p d U) := by
    unfold omegaHaarCompletion_commutator
    rw [h]
  rw [he,omegaHaarSkewOperator_difference p (omegaHaarCompletion_commutator p a d)
    (omegaHaarSkewOperator_commutator p a d)]
  unfold omegaHaarCompletion_commutator
  simp only [omegaHaarAngle,h,omegaHaarCompletion_reminimize_idem]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact CRing.add_sub_add_right _ _ _

theorem omegaHaarAngle_square_fixed_iff (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (h : omegaHaarCompletion_reminimize p a U = U) :
    omegaHaarAngle p a d (omegaHaarAngle p a d U) = omegaHaarAngle p a d U ↔
      omegaHaarCompletion_commutator p a d U = omegaHaarCompletion_zero p := by
  rw [← omegaHaarCompletion_difference_zero_iff p (omegaHaarAngle p a d (omegaHaarAngle p a d U)) (omegaHaarAngle p a d U),
    ← omegaHaarAngle_commutator_square_fixed p a d U h,omegaHaarCompletion_commutator_square_zero_iff]

theorem omegaHaarAngle_binaryTernary_not_idempotent (o : OmegaNode TreeN.zero) :
    omegaHaarAngle o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o)
      (omegaHaarAngle o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) (omegaHaarTernaryCommutatorWitness o)) ≠
    omegaHaarAngle o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) (omegaHaarTernaryCommutatorWitness o) := by
  intro h
  exact omegaHaarCompletion_binaryTernary_commutator_nonzero o
    ((omegaHaarAngle_square_fixed_iff o _ _ _ (omegaHaarTernaryCommutatorWitness_fixed o)).mp h)

theorem omegaHaarAngle_has_nonidempotent_compression (o : OmegaNode TreeN.zero) :
    ∃ a d : OmegaHaarAnchorIndex, ∃ U : OmegaHaarNamedEnergyCompletion o,
      omegaHaarAngle o a d (omegaHaarAngle o a d U) ≠ omegaHaarAngle o a d U :=
  ⟨omegaHaarWitnessTernaryIndex o,omegaHaarWitnessBinaryIndex o,omegaHaarTernaryCommutatorWitness o,
    omegaHaarAngle_binaryTernary_not_idempotent o⟩

theorem omegaHaarAngle_defect_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (h : omegaHaarCompletion_reminimize p a U = U) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_commutator p a d U) =
      omegaHaarCompletion_pair p U (omegaHaarCompletion_difference p (omegaHaarAngle p a d U) (omegaHaarAngle p a d (omegaHaarAngle p a d U))) := by
  rw [omegaHaarCompletion_commutator_square_energy,omegaHaarAngle_commutator_square_fixed p a d U h,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  exact LocalStar.neg_sub_eq _ _

end Rootless
end LocalStar
