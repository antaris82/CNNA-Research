import Rootless_Global.G583HaarProjectorDefectAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId

theorem r163ASquare_P_cert :
    polyCheck ((PE.var TreeN.zero + -PE.var (TreeN.succ TreeN.zero)) + -(PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + -PE.var (TreeN.succ TreeN.zero)))
      ((PE.var TreeN.zero + -PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel

theorem r163ASquare_P_commutes (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a
      (omegaHaarProjectorDifference p a d (omegaHaarProjectorDifference p a d U)) =
    omegaHaarProjectorDifference p a d (omegaHaarProjectorDifference p a d
      (omegaHaarCompletion_reminimize p a U)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarProjectorDifference
  simp only [omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U)),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))]) r163ASquare_P_cert

theorem r163ASquare_Q_cert :
    polyCheck ((PE.var TreeN.zero + -PE.var (TreeN.succ TreeN.zero)) + -(PE.var TreeN.zero + -PE.var (TreeN.succ (TreeN.succ TreeN.zero))))
      ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + -(PE.var (TreeN.succ TreeN.zero) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel

theorem r163ASquare_Q_commutes (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p d
      (omegaHaarProjectorDifference p a d (omegaHaarProjectorDifference p a d U)) =
    omegaHaarProjectorDifference p a d (omegaHaarProjectorDifference p a d
      (omegaHaarCompletion_reminimize p d U)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarProjectorDifference
  simp only [omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U)),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))]) r163ASquare_Q_cert

theorem r163BSquare_P_cert :
    polyCheck ((((PE.var TreeN.zero + PE.var (TreeN.succ TreeN.zero)) + -PE.var TreeN.zero) + ((PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + PE.var (TreeN.succ TreeN.zero)) + -PE.var (TreeN.succ TreeN.zero))) + -((PE.var TreeN.zero + PE.var (TreeN.succ TreeN.zero)) + -PE.var TreeN.zero))
      ((((PE.var TreeN.zero + PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var TreeN.zero) + ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) + -((PE.var TreeN.zero + PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + -PE.var TreeN.zero)) = true := by decide +kernel

theorem r163BSquare_P_commutes (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a
      (omegaHaarProjectorCenteredSum p a d (omegaHaarProjectorCenteredSum p a d U)) =
    omegaHaarProjectorCenteredSum p a d (omegaHaarProjectorCenteredSum p a d
      (omegaHaarCompletion_reminimize p a U)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarProjectorCenteredSum
  simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U)),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))]) r163BSquare_P_cert

theorem r163BSquare_Q_cert :
    polyCheck ((((PE.var TreeN.zero + PE.var (TreeN.succ TreeN.zero)) + -PE.var TreeN.zero) + ((PE.var TreeN.zero + PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + -((PE.var TreeN.zero + PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero))))
      ((((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + ((PE.var (TreeN.succ TreeN.zero) + PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel

theorem r163BSquare_Q_commutes (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p d
      (omegaHaarProjectorCenteredSum p a d (omegaHaarProjectorCenteredSum p a d U)) =
    omegaHaarProjectorCenteredSum p a d (omegaHaarProjectorCenteredSum p a d
      (omegaHaarCompletion_reminimize p d U)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarProjectorCenteredSum
  simp only [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U)),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d U),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))]) r163BSquare_Q_cert

theorem r163KSquare_P_cert :
    polyCheck ((PE.var TreeN.zero + -PE.var (TreeN.succ TreeN.zero)) + -(PE.var TreeN.zero + -PE.var (TreeN.succ (TreeN.succ TreeN.zero))))
      ((PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + -PE.var (TreeN.succ TreeN.zero)) + -(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel

theorem r163KSquare_P_commutes (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a
      (omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d U)) =
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d
      (omegaHaarCompletion_reminimize p a U)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarCompletion_commutator
  simp only [omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U)))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))))]) r163KSquare_P_cert

theorem r163KSquare_Q_cert :
    polyCheck ((PE.var TreeN.zero + -PE.var (TreeN.succ TreeN.zero)) + -(PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + -PE.var (TreeN.succ TreeN.zero)))
      ((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + -PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) + -(PE.var (TreeN.succ (TreeN.succ TreeN.zero)) + -PE.var TreeN.zero)) = true := by decide +kernel

theorem r163KSquare_Q_commutes (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p d
      (omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d U)) =
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d
      (omegaHaarCompletion_reminimize p d U)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold omegaHaarCompletion_commutator
  simp only [omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U)))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))),
    omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U))))]) r163KSquare_Q_cert

end Rootless
end LocalStar
