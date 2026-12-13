import Rootless_Global.G569HaarAngleCompression
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId

def omegaHaarProjectorDifference (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a U) (omegaHaarCompletion_reminimize p d U)

def omegaHaarProjectorCenteredSum (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p
    (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a U) (omegaHaarCompletion_reminimize p d U)) U

theorem omegaHaarProjectorDifference_selfAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarProjectorDifference p a d U) V =
      omegaHaarCompletion_pair p U (omegaHaarProjectorDifference p a d V) := by
  unfold omegaHaarProjectorDifference
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

theorem omegaHaarProjectorCenteredSum_selfAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarProjectorCenteredSum p a d U) V =
      omegaHaarCompletion_pair p U (omegaHaarProjectorCenteredSum p a d V) := by
  unfold omegaHaarProjectorCenteredSum
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

theorem r162Projector_product_scalar_cert :
    polyCheck ((PE.var TreeN.zero + PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + -PE.var TreeN.zero) +
      -(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + PE.var (TreeN.succ TreeN.zero) + -PE.var (TreeN.succ TreeN.zero)))
      (PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel

theorem omegaHaarProjectorDifference_centered_product (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarProjectorDifference p a d (omegaHaarProjectorCenteredSum p a d U) =
      omegaHaarCompletion_commutator p a d U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarProjectorDifference omegaHaarProjectorCenteredSum omegaHaarCompletion_commutator
  simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U)),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))])
    r162Projector_product_scalar_cert

theorem omegaHaarProjectorCenteredSum_difference_product (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarProjectorCenteredSum p a d (omegaHaarProjectorDifference p a d U) =
      omegaHaarCompletion_neg p (omegaHaarCompletion_commutator p a d U) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← omegaHaarProjectorCenteredSum_selfAdjoint p a d C,
    ← omegaHaarProjectorDifference_selfAdjoint p a d (omegaHaarProjectorCenteredSum p a d C),
    omegaHaarProjectorDifference_centered_product,omegaHaarCompletion_commutator_skew,
    omegaHaarCompletion_pair_neg_right]

theorem r162Projector_square_scalar_cert :
    polyCheck (((PE.var (TreeN.zero) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ TreeN.zero))) +
      ((PE.var (TreeN.zero) + PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + -PE.var (TreeN.zero)) + (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + PE.var (TreeN.succ TreeN.zero) + -PE.var (TreeN.succ TreeN.zero)) + -(PE.var (TreeN.zero) + PE.var (TreeN.succ TreeN.zero) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))
      (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel

theorem omegaHaarProjector_squares_partition (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p
      (omegaHaarProjectorDifference p a d (omegaHaarProjectorDifference p a d U))
      (omegaHaarProjectorCenteredSum p a d (omegaHaarProjectorCenteredSum p a d U)) = U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarProjectorDifference omegaHaarProjectorCenteredSum
  simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U)),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U)),
    omegaHaarCompletion_pair p C U]) r162Projector_square_scalar_cert

theorem omegaHaarProjectorDifference_square_nonneg (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    𝟘 ≤ omegaHaarCompletion_pair p U
      (omegaHaarProjectorDifference p a d (omegaHaarProjectorDifference p a d U)) := by
  rw [← omegaHaarProjectorDifference_selfAdjoint,omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_energy_nonneg p _

theorem omegaHaarProjectorCenteredSum_square_nonneg (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    𝟘 ≤ omegaHaarCompletion_pair p U
      (omegaHaarProjectorCenteredSum p a d (omegaHaarProjectorCenteredSum p a d U)) := by
  rw [← omegaHaarProjectorCenteredSum_selfAdjoint,omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_energy_nonneg p _

theorem omegaHaarProjector_energy_partition (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarProjectorDifference p a d U) +
      omegaHaarCompletion_energy p (omegaHaarProjectorCenteredSum p a d U) =
      omegaHaarCompletion_energy p U := by
  rw [← omegaHaarCompletion_pair_self p (omegaHaarProjectorDifference p a d U),
    ← omegaHaarCompletion_pair_self p (omegaHaarProjectorCenteredSum p a d U),
    omegaHaarProjectorDifference_selfAdjoint,omegaHaarProjectorCenteredSum_selfAdjoint,
    ← omegaHaarCompletion_pair_add_right,omegaHaarProjector_squares_partition,omegaHaarCompletion_pair_self]


theorem omegaHaarProjectorDifference_neg (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarProjectorDifference p a d (omegaHaarCompletion_neg p U) =
      omegaHaarCompletion_neg p (omegaHaarProjectorDifference p a d U) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarProjectorDifference
  rw [omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_reminimize_neg,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_difference_right]
  rw [neg_add,neg_neg]

theorem omegaHaarProjector_commutator_square_factor (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d U) =
      omegaHaarCompletion_neg p (omegaHaarProjectorDifference p a d
        (omegaHaarProjectorDifference p a d (omegaHaarProjectorCenteredSum p a d
          (omegaHaarProjectorCenteredSum p a d U)))) := by
  calc
    _ = omegaHaarProjectorDifference p a d (omegaHaarProjectorCenteredSum p a d
        (omegaHaarProjectorDifference p a d (omegaHaarProjectorCenteredSum p a d U))) := by
      rw [omegaHaarProjectorDifference_centered_product,omegaHaarProjectorDifference_centered_product]
    _ = omegaHaarProjectorDifference p a d (omegaHaarCompletion_neg p
        (omegaHaarCompletion_commutator p a d (omegaHaarProjectorCenteredSum p a d U))) := by
      rw [omegaHaarProjectorCenteredSum_difference_product]
    _ = _ := by
      rw [omegaHaarProjectorDifference_neg,omegaHaarProjectorDifference_centered_product]

end Rootless
end LocalStar
