import Rootless_Global.G22SpineTranslationCovariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless


theorem omegaTranslatePullback_inverse (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) :
    omegaTranslatePullback axis (-t)
      (omegaTranslatePullback axis t U) = U := by
  funext v
  change U (omegaTranslate axis t (omegaTranslate axis (-t) v)) = U v
  rw [omegaTranslate_rightInverse]

theorem omegaTranslatePullback_rightInverse (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) :
    omegaTranslatePullback axis t
      (omegaTranslatePullback axis (-t) U) = U := by
  funext v
  change U (omegaTranslate axis (-t) (omegaTranslate axis t v)) = U v
  rw [omegaTranslate_inverse]

theorem omegaEnergyBound_translate_iff (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) (M : QStar) :
    omegaEnergyBound axis (omegaTranslatePullback axis t U) M ↔
      omegaEnergyBound axis U M := by
  constructor
  · intro h
    have h' := omegaEnergyBound_translatePullback axis (-t)
      (omegaTranslatePullback axis t U) M h
    rw [omegaTranslatePullback_inverse] at h'
    exact h'
  · exact omegaEnergyBound_translatePullback axis t U M

theorem omegaBoundedEnergy_translate_iff (axis : TreeN) (t : TreeZ)
    (U : OmegaNode axis → QStar) :
    omegaBoundedEnergy axis (omegaTranslatePullback axis t U) ↔
      omegaBoundedEnergy axis U := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := h
    exact ⟨M, (omegaEnergyBound_translate_iff axis t U M).mp hM⟩
  · exact omegaBoundedEnergy_translatePullback axis t U

end Rootless
end LocalStar
