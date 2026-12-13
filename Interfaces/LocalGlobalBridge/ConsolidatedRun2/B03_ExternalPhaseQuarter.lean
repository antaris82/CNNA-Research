import Rootless_Global.G603MarkedShellSpinAction
import Rootless_Global.G681HaarExternalPhaseInverse

open CSR CRing TField TOField TreeR

namespace LocalStar.Rootless.Run2B03

theorem externalQuarterRealAxis (p : OmegaNode TreeN.zero) (A : R174Vector p) :
    r180ExternalPhase p (fun X => X) (𝟘, 𝟙) (A, omegaHaarCompletion_zero p) =
      (omegaHaarCompletion_zero p, A) := by
  apply Prod.ext
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_real_pair]
    simp only [omegaHaarCompletion_pair_zero_right, zero_mul, mul_zero,
      add_neg_cancel, add_zero]
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_imag_pair]
    simp only [omegaHaarCompletion_pair_zero_right, zero_mul, one_mul, neg_zero,
      zero_add, add_zero]

theorem externalQuarterChangesPair (p : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    let X : R180ComplexVector p := (r163EdgeUnit p e, omegaHaarCompletion_zero p)
    let E := r180ExternalPhase p (fun Y => Y) (𝟘, 𝟙)
    r173RotationUnit (𝟘, 𝟙) ∧ r179ExternalComplexPair p (E X) (E X) ≠
      r179ExternalComplexPair p X X := by
  dsimp only
  constructor
  · change (𝟘 : TreeR QStar) * 𝟘 + 𝟙 * 𝟙 = 𝟙
    rw [zero_mul, one_mul, zero_add]
  · intro same
    have sign := congrArg Prod.fst same
    have opposite : (-𝟙 : TreeR QStar) = 𝟙 := by
      simpa only [externalQuarterRealAxis, r179ExternalComplexPair,
        omegaHaarCompletion_pair_zero_right, omegaHaarCompletion_pair_zero_left,
        r163EdgeUnit_pair_self, neg_zero, zero_add, add_zero] using sign
    exact TreeR.zero_ne_one (r166Real_eq_neg_zero (𝟙 : TreeR QStar) opposite.symm).symm

end LocalStar.Rootless.Run2B03

#print axioms LocalStar.Rootless.Run2B03.externalQuarterRealAxis
#print axioms LocalStar.Rootless.Run2B03.externalQuarterChangesPair
