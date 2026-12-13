import Rootless_Global.G473HaarDepthCutConvergence
import Rootless_Global.G466HaarRelativeAdjoint
import Rootless_Global.G0j38GeneralEnergyLimitBounded

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarFiniteLift_zero (b : TreeN) (root : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift b root FinPot.zero = fun _ => 𝟘 := by
  funext v
  unfold omegaHaarFiniteLift omegaAddConstant omegaHaarCoefficientPotential
  have h : ∀ u : Word (Child (TreeN.succ (TreeN.succ b))),
      omegaHaarCodeAmplitude b FinPot.zero u = fun _ => 𝟘 := by
    intro u
    funext k
    unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
    split <;> rfl
  have hs : sumL (omegaHaarCoefficientList _ (FinPot.zero : FinPot (TreeN.succ (TreeN.succ b))))
      (fun u => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u)
        (omegaHaarCodeAmplitude b FinPot.zero u) v) = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    rw [h u,omegaShiftedHaarMode_zeroAmplitude]
  rw [hs,zero_add]
  rfl

theorem omegaHaarFiniteLift_neg (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) :
    omegaHaarFiniteLift b root p.neg = fun v => -omegaHaarFiniteLift b root p v := by
  funext v
  have hp : FinPot.Eqv (p.add p.neg) FinPot.zero := fun w => add_neg_cancel (p.fn w)
  have h := congrFun ((omegaHaarFiniteLift_add b root p p.neg).symm.trans
    ((omegaHaarFiniteLift_congr b root hp).trans (omegaHaarFiniteLift_zero b root))) v
  change omegaHaarFiniteLift b root p v + omegaHaarFiniteLift b root p.neg v = 𝟘 at h
  exact CRing.add_left_cancel (h.trans (add_neg_cancel (omegaHaarFiniteLift b root p v)).symm)

theorem omegaHaarFiniteLift_sub (b : TreeN) (root : OmegaNode TreeN.zero)
    (p r : FinPot (TreeN.succ (TreeN.succ b))) :
    omegaHaarFiniteLift b root (p.sub r) = fun v => omegaHaarFiniteLift b root p v + -omegaHaarFiniteLift b root r v := by
  unfold FinPot.sub
  rw [omegaHaarFiniteLift_add,omegaHaarFiniteLift_neg]

theorem omegaHaarFiniteLift_root (b : TreeN) (root : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) : omegaHaarFiniteLift b root p root = p.fn [] := by
  unfold omegaHaarFiniteLift omegaAddConstant omegaHaarCoefficientPotential
  have hs : sumL (omegaHaarCoefficientList _ p) (fun u => omegaShiftedHaarMode (TreeN.succ b)
      (omegaSelectedWordNode TreeN.zero root u) (omegaHaarCodeAmplitude b p u) root) = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    let a := omegaSelectedWordNode TreeN.zero root u
    have ha : OmegaInCone TreeN.zero root a := ⟨ArityEmbedding.wordOmega u,rfl⟩
    letI : Decidable (OmegaInCone TreeN.zero a root) := omegaConeDecidable a root
    change omegaShiftedHaarMode (TreeN.succ b) a (omegaHaarCodeAmplitude b p u) root = 𝟘
    by_cases h : OmegaInCone TreeN.zero a root
    · have he : a = root := omegaInCone_antisymm a root h ha
      rw [he,omegaShiftedHaarMode_root]
    · exact omegaShiftedHaarMode_exterior _ _ _ _ h
  rw [hs,zero_add]

theorem omegaHaarFiniteEnergyPair_form_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (p : FinPot q) :
    omegaHaarFiniteEnergyPair p p ≤ (omegaHaarFormNorm q hq hp).sq p := by
  change omegaHaarFiniteEnergyPair p p ≤ omegaHaarWeightedPair p p + omegaHaarFiniteEnergyPair p p
  have hh := TOField.add_le_add_right (omegaHaarFiniteEnergyPair p p) (omegaHaarWeightedPair_nonneg hq p)
  rw [zero_add] at hh
  exact hh

theorem omegaHaarFiniteLift_difference_bound (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (p r : FinPot (TreeN.succ (TreeN.succ b))) (hP : OmegaHaarFiniteBalanced p) (hR : OmegaHaarFiniteBalanced r)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    omegaEnergyBound TreeN.zero (fun v => omegaHaarFiniteLift b root p v + -omegaHaarFiniteLift b root r v)
      ((omegaHaarFormNorm _ hq hp).sq (p.sub r)) := by
  have hb : OmegaHaarFiniteBalanced (p.sub r) :=
    omegaHaarFiniteBalanced_add p r.neg hP (omegaHaarFiniteBalanced_neg r hR)
  have he := (omegaHaarFiniteLift_energy_pair b root (p.sub r) hb hq z label hl).1
  rw [omegaHaarFiniteLift_sub] at he
  intro F hF
  exact TOField.le_trans (he F hF) (omegaHaarFiniteEnergyPair_form_le hq hp (p.sub r))

theorem omegaHaarFormStage_energyCauchy (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaGeneralEnergyCauchy (fun n => omegaHaarFiniteLift b root (X.seq n)) X.mod := by
  intro k n m hn hm F hF
  have h := omegaHaarFiniteLift_difference_bound b root hq hp (X.seq n) (X.seq m) (hX n) (hX m) z label hl F hF
  exact TOField.le_trans h (TOField.le_trans (X.cauchy k n m hn hm) (Energy.epsq_le_eps k))

end Rootless
end LocalStar
