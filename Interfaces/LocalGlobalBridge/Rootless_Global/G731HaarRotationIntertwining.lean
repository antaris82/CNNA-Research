import Rootless_Global.G568HaarResponseCovariance
import Rootless_Global.G571HaarComplexSpectralFiber

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r188Commutator_rebase (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_commutator p a d U) =
      omegaHaarCompletion_commutator t a d (omegaHaarCompletion_rebase p t U) := by
  unfold omegaHaarCompletion_commutator
  simp only [omegaHaarCompletion_rebase_difference,omegaHaarCompletion_reminimize_rebase]

theorem r188Complex_rebase (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarSpectralComplex p a d r U) =
      omegaHaarSpectralComplex t a d r (omegaHaarCompletion_rebase p t U) := by
  unfold omegaHaarSpectralComplex
  rw [omegaHaarCompletion_rebase_scale,r188Commutator_rebase]

theorem r188Complex_intertwine (p t : OmegaNode TreeN.zero) (a d a' d' : OmegaHaarAnchorIndex)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion t)
    (hdiff : ∀ U V, T (omegaHaarCompletion_difference p U V) = omegaHaarCompletion_difference t (T U) (T V))
    (hscale : ∀ r U, T (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale t r (T U))
    (ha : ∀ U, T (omegaHaarCompletion_reminimize p a U) = omegaHaarCompletion_reminimize t a' (T U))
    (hd : ∀ U, T (omegaHaarCompletion_reminimize p d U) = omegaHaarCompletion_reminimize t d' (T U))
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    T (omegaHaarSpectralComplex p a d r U) = omegaHaarSpectralComplex t a' d' r (T U) := by
  unfold omegaHaarSpectralComplex omegaHaarCompletion_commutator
  simp only [hscale,hdiff,ha,hd]

theorem r188ComplexSquare_rebase (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarSpectralComplex p a d r (omegaHaarSpectralComplex p a d r U) = omegaHaarCompletion_neg p U) :
    omegaHaarSpectralComplex t a d r (omegaHaarSpectralComplex t a d r (omegaHaarCompletion_rebase p t U)) =
      omegaHaarCompletion_neg t (omegaHaarCompletion_rebase p t U) := by
  have he := congrArg (omegaHaarCompletion_rebase p t) h
  rw [r188Complex_rebase p t a d r (omegaHaarSpectralComplex p a d r U),
    r188Complex_rebase p t a d r U,omegaHaarCompletion_rebase_neg] at he
  exact he

end Rootless
end LocalStar
