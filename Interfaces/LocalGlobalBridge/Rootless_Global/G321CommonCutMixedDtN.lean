import Rootless_Global.G320CommonCutEnergy
import Rootless_Global.G116IndependentFluxSymmetry
import Rootless_Global.G26PrimitiveGradientUniqueness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaFiniteCutTruncation_add
    (a : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U V : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCutTruncation a F (fun v => U v + V v) =
      (fun v => omegaFiniteCutTruncation a F U v + omegaFiniteCutTruncation a F V v) := by
  apply omegaPotential_eq_of_finite_support_drops _ _ a F
  · rw [omegaFiniteCutTruncation_anchor, omegaFiniteCutTruncation_anchor,
      omegaFiniteCutTruncation_anchor]
  · intro e he
    rw [omegaFiniteCutTruncation_drop_inside a F hF _ e he,
      omegaEdgeDrop_add_potentials TreeN.zero U V e,
      omegaEdgeDrop_add_potentials TreeN.zero (omegaFiniteCutTruncation a F U) (omegaFiniteCutTruncation a F V) e,
      omegaFiniteCutTruncation_drop_inside a F hF U e he,
      omegaFiniteCutTruncation_drop_inside a F hF V e he]
  · exact omegaFiniteCutTruncation_drop_outside a F _
  · intro e he
    rw [omegaEdgeDrop_add_potentials,
      omegaFiniteCutTruncation_drop_outside a F U e he,
      omegaFiniteCutTruncation_drop_outside a F V e he, zero_add]

theorem omegaFiniteBoundaryValue_add_test
    (a : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (g h k : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue a vs ha g (fun v => h v + k v) =
      omegaIndependentBoundaryCurrentValue a vs ha g h + omegaIndependentBoundaryCurrentValue a vs ha g k := by
  have hh := omegaIndependentFlux_linear_test a vs ha g h k 𝟙
    (omegaIndependentBoundaryCurrentValue a vs ha g h)
    (omegaIndependentBoundaryCurrentValue a vs ha g k)
    (omegaIndependentBoundaryCurrentValue_correct a vs ha g h)
    (omegaIndependentBoundaryCurrentValue_correct a vs ha g k)
  have hf : (fun v => h v + (𝟙 : QStar) * k v) = (fun v => h v + k v) := by
    funext v
    rw [one_mul]
  rw [hf, one_mul] at hh
  exact omegaIndependentBoundaryCurrentValue_unique a vs ha g (fun v => h v + k v) _ hh

theorem omegaFiniteBoundaryValue_add_source
    (a : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (g h k : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue a vs ha (fun v => g v + h v) k =
      omegaIndependentBoundaryCurrentValue a vs ha g k + omegaIndependentBoundaryCurrentValue a vs ha h k := by
  have hh := omegaIndependentFlux_linear_source a vs ha g h k 𝟙
    (omegaIndependentBoundaryCurrentValue a vs ha g k)
    (omegaIndependentBoundaryCurrentValue a vs ha h k)
    (omegaIndependentBoundaryCurrentValue_correct a vs ha g k)
    (omegaIndependentBoundaryCurrentValue_correct a vs ha h k)
  have hf : (fun v => g v + (𝟙 : QStar) * h v) = (fun v => g v + h v) := by
    funext v
    rw [one_mul]
  rw [hf, one_mul] at hh
  exact omegaIndependentBoundaryCurrentValue_unique a vs ha (fun v => g v + h v) k _ hh

theorem omegaFiniteBoundaryValue_comm
    (a : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue a vs ha g h =
      omegaIndependentBoundaryCurrentValue a vs ha h g := by
  apply (omegaIndependentBoundaryCurrentValue_unique a vs ha h g _ _).symm
  exact omegaIndependentFlux_symmetric a vs ha g h _
    (omegaIndependentBoundaryCurrentValue_correct a vs ha g h)

def omegaCutFiniteDtNCross (a : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) : QStar :=
  omegaIndependentBoundaryCurrentValue a (omegaCutSupportTerminals a F) (Or.inl rfl)
    (omegaFiniteCutTruncation a F U) (omegaFiniteCutTruncation a F V)

theorem omegaCutFiniteDtN_polarization
    (a : OmegaNode TreeN.zero) (U V : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaCutFiniteDtNEnergy a (fun v => U v + V v) F =
      omegaCutFiniteDtNEnergy a U F + omegaCutFiniteDtNEnergy a V F +
        (omegaCutFiniteDtNCross a U V F + omegaCutFiniteDtNCross a U V F) := by
  let vs : List (OmegaNode TreeN.zero) := a :: omegaGradientSupportTerminals F
  let ha : InL a vs := Or.inl rfl
  let g := omegaFiniteCutTruncation a F U
  let h := omegaFiniteCutTruncation a F V
  have hmain : omegaIndependentBoundaryCurrentValue a vs ha (fun v => g v + h v) (fun v => g v + h v) =
      omegaIndependentBoundaryCurrentValue a vs ha g g + omegaIndependentBoundaryCurrentValue a vs ha h h +
        (omegaIndependentBoundaryCurrentValue a vs ha g h + omegaIndependentBoundaryCurrentValue a vs ha g h) := by
    rw [omegaFiniteBoundaryValue_add_source a vs ha g h (fun v => g v + h v),
      omegaFiniteBoundaryValue_add_test a vs ha g g h,
      omegaFiniteBoundaryValue_add_test a vs ha h g h,
      omegaFiniteBoundaryValue_comm a vs ha h g]
    simp only [add_assoc, add_comm, add_left_comm]
  change omegaIndependentBoundaryCurrentValue a vs ha
      (omegaFiniteCutTruncation a F (fun v => U v + V v))
      (omegaFiniteCutTruncation a F (fun v => U v + V v)) = _
  rw [omegaFiniteCutTruncation_add a F hF U V]
  exact hmain

theorem omegaBalancedCommonCut_mixedDtN_converges
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaCutFiniteDtNCross a
        (omegaBalancedSidePotential (TreeN.succ b) z label A)
        (omegaBalancedSidePotential (TreeN.succ b) z label B)
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
          (TreeN.succ (TreeN.succ b)) n)))
      (omegaBalancedCrossEnergy b z label hl A B) := by
  have h := omegaBalancedCommonCut_polarization_converges b z label hl A B a
  have hf : (fun n => TreeR.ofQ omegaHalfQ *
        ((omegaBalancedCommonCutDtNEnergy b z label hl (fun c => A c + B c) a n +
          -omegaBalancedCommonCutDtNEnergy b z label hl A a n) +
          -omegaBalancedCommonCutDtNEnergy b z label hl B a n)) =
      (fun n => TreeR.ofQ (omegaCutFiniteDtNCross a
        (omegaBalancedSidePotential (TreeN.succ b) z label A)
        (omegaBalancedSidePotential (TreeN.succ b) z label B)
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
          (TreeN.succ (TreeN.succ b)) n))) := by
    funext n
    let F := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
      (TreeN.succ (TreeN.succ b)) n
    let U := omegaBalancedSidePotential (TreeN.succ b) z label A
    let V := omegaBalancedSidePotential (TreeN.succ b) z label B
    have hp := omegaCutFiniteDtN_polarization a U V F (omegaSectorEdgeCut_nodup _ _ _ _)
    have hsum : omegaBalancedSidePotential (TreeN.succ b) z label (fun c => A c + B c) =
        (fun v => U v + V v) := omegaBalancedSidePotential_add (TreeN.succ b) z label A B
    change TreeR.ofQ omegaHalfQ *
      ((TreeR.ofQ (omegaCutFiniteDtNEnergy a
        (omegaBalancedSidePotential (TreeN.succ b) z label (fun c => A c + B c)) F) +
        -TreeR.ofQ (omegaCutFiniteDtNEnergy a U F)) +
        -TreeR.ofQ (omegaCutFiniteDtNEnergy a V F)) = TreeR.ofQ (omegaCutFiniteDtNCross a U V F)
    rw [hsum, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, hp]
    have he : (omegaCutFiniteDtNEnergy a U F + omegaCutFiniteDtNEnergy a V F +
        (omegaCutFiniteDtNCross a U V F + omegaCutFiniteDtNCross a U V F) +
        -omegaCutFiniteDtNEnergy a U F) + -omegaCutFiniteDtNEnergy a V F =
        omegaCutFiniteDtNCross a U V F + omegaCutFiniteDtNCross a U V F := by
      simp only [add_assoc, add_comm, add_left_comm, add_neg_cancel, zero_add]
    rw [he, ← TreeR.ofQ_mul, omegaHalfQ_double]
  rw [hf] at h
  exact h

end Rootless
end LocalStar
