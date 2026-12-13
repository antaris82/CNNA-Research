import Rootless_Global.G16SiblingFiniteCuts
import Rootless_Global.G21FiniteMeanProjection
import Rootless_Global.G32FiniteSeriesVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteMean_constant_of_nonempty {α : Type}
    (L : List α) (hne : ∃ x, InL x L) (q : QStar) :
    omegaFiniteMean L (fun _ => q) = q := by
  have hn : (natCast (countL L) : QStar) ≠ 𝟘 :=
    (ne_of_lt (omegaFiniteCountPositive L hne)).symm
  unfold omegaFiniteMean
  rw [omegaFiniteSumConstant, ← mul_assoc, LocalStar.inv_mul_self hn, one_mul]

theorem omegaFiniteMean_neg {α : Type} (L : List α) (f : α → QStar) :
    omegaFiniteMean L (fun x => -f x) = -omegaFiniteMean L f := by
  unfold omegaFiniteMean
  rw [sumL_neg, mul_neg]

theorem omegaSiblingMeanDrop_eq (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hne : ∃ c, InL c cs)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteMean cs (fun c => omegaEdgeDrop TreeN.zero U (v, c)) =
      U v + -omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c)) := by
  change omegaFiniteMean cs
      (fun c => U v + -U (omegaStep TreeN.zero v c)) = _
  rw [omegaFiniteMean_add, omegaFiniteMean_constant_of_nonempty cs hne,
    omegaFiniteMean_neg]

theorem omegaSiblingMeanDrop_energyBound
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (hcs : NodupL cs)
    (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E) :
    natCast (countL cs) *
      ((U v + -omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c))) *
       (U v + -omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c)))) ≤ E := by
  have hvariance := omegaSeriesEnergy_lower cs hne
    (fun c => omegaEdgeDrop TreeN.zero U (v, c))
  rw [omegaSiblingMeanDrop_eq v cs hne U] at hvariance
  have hbound := hE (omegaSiblingEdges v cs) (omegaSiblingEdges_nodup v cs hcs)
  unfold omegaEnergyOn omegaSiblingEdges at hbound
  rw [omegaSiblingSumMap] at hbound
  change sumL cs (fun c => omegaEdgeDrop TreeN.zero U (v, c) *
    omegaEdgeDrop TreeN.zero U (v, c)) ≤ E at hbound
  exact TOField.le_trans hvariance hbound

theorem omegaSiblingMeanDrop_normalizedEnergyBound
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (hcs : NodupL cs)
    (U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E) :
    ((U v + -omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c))) *
       (U v + -omegaFiniteMean cs (fun c => U (omegaStep TreeN.zero v c)))) ≤
      inv (natCast (countL cs)) * E := by
  have hnpos : 𝟘 < (natCast (countL cs) : QStar) :=
    omegaFiniteCountPositive cs hne
  have hn : (natCast (countL cs) : QStar) ≠ 𝟘 := (ne_of_lt hnpos).symm
  have h := TOField.mul_le_mul_of_nonneg_left
    (TOField.le_of_lt (TOField.inv_pos hnpos))
    (omegaSiblingMeanDrop_energyBound v cs hne hcs U E hE)
  rw [← mul_assoc, LocalStar.inv_mul_self hn, one_mul] at h
  exact h

end Rootless
end LocalStar
