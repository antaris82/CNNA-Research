import Rootless_Global.G766CompModulusDischarge
import Rootless_Global.G472StrictHaarFormDomain
import Rootless_Global.G100IndependentMultiTerminalExistence
import Rootless_Global.G110OmegaT4AlgebraTransportGate
import Rootless_Global.G198RepresentedDualAlgebra
import Rootless_Global.G342FiniteCoMovingVariations
import Rootless_Global.G395TerminalResponseLoop
import Rootless_F0_A0.PrimitiveOmegaCore
import LocalStar.ResponseGenesisActualFrameRead
import LocalGlobalBridge.GraphComparison
import LocalStar.CliffordBivectorLie
import LocalStar.ScalarSearch
import Rootless_Global.G635HaarReversibleMarkingSteps
import TreeAnalysis.RealOrderApartness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem r38BinaryArity_pos : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one) :=
  TOField.natCast_pos (TreeN.zero_lt_succ TreeN.one)

theorem r38BinaryArity_form_nonneg :
    (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙 := by
  have h : (natCast (TreeN.succ TreeN.one) : QStar) + -𝟙 = 𝟙 := by
    change (𝟙 + natCast TreeN.one : QStar) + -𝟙 = 𝟙
    rw [natCast_one]
    exact add_sub_cancel_right _ _
  rw [h]
  exact zero_le_one

theorem r38_omegaBinaryHaarFormDomain_strict
    :
    ∃ x, OmegaHaarTrackedBoundary (TreeN.succ TreeN.one) r38BinaryArity_pos x ∧ ¬ OmegaHaarTrackedFormDomain r38BinaryArity_pos r38BinaryArity_form_nonneg x :=
  omegaBinaryHaarFormDomain_strict r38BinaryArity_pos r38BinaryArity_form_nonneg

theorem r38_omegaBinaryHaarFormWitness_cut
    (H : TreeN) :
    omegaHaarDepthCut r38BinaryArity_pos H (omegaBinaryHaarFormWitness r38BinaryArity_pos r38BinaryArity_form_nonneg) =
      Energy.embed (omegaHaarWeightedForm _ r38BinaryArity_pos) (omegaBinaryHaarSeriesPot (fun n => eps n) H) :=
  omegaBinaryHaarFormWitness_cut r38BinaryArity_pos r38BinaryArity_form_nonneg H

theorem r38_omegaBinaryHaarFormWitness_domain
    :
    OmegaHaarTrackedFormDomain r38BinaryArity_pos r38BinaryArity_form_nonneg (omegaBinaryHaarFormWitness r38BinaryArity_pos r38BinaryArity_form_nonneg) :=
  omegaBinaryHaarFormWitness_domain r38BinaryArity_pos r38BinaryArity_form_nonneg

theorem r38_omegaBinaryHaarFormWitness_not_operator
    :
    ¬ ∃ y, OmegaHaarTrackedOperatorGraph r38BinaryArity_pos (omegaBinaryHaarFormWitness r38BinaryArity_pos r38BinaryArity_form_nonneg) y :=
  omegaBinaryHaarFormWitness_not_operator r38BinaryArity_pos r38BinaryArity_form_nonneg

theorem r38_omegaBinaryHaarOperatorDomain_strict
    :
    ∃ x, OmegaHaarTrackedFormDomain r38BinaryArity_pos r38BinaryArity_form_nonneg x ∧ ¬ ∃ y, OmegaHaarTrackedOperatorGraph r38BinaryArity_pos x y :=
  omegaBinaryHaarOperatorDomain_strict r38BinaryArity_pos r38BinaryArity_form_nonneg

theorem r38_omegaBinaryHaarSeriesLayer_form
    (a : TreeN → QStar) (n : TreeN) :
    (omegaHaarFormNorm _ r38BinaryArity_pos r38BinaryArity_form_nonneg).sq (omegaBinaryHaarSeriesLayer a n) =
      a n * a n + omegaHaarEnergyRate (TreeN.succ TreeN.one) n * (a n * a n) :=
  omegaBinaryHaarSeriesLayer_form r38BinaryArity_pos r38BinaryArity_form_nonneg a n

theorem r38_omegaBinaryHaarSeriesOperator_norm
     (H : TreeN) :
    (omegaHaarWeightedForm _ r38BinaryArity_pos).sq (omegaHaarSpectralPot (omegaBinaryHaarSeriesPot (fun n => eps n) H)) = natCast H :=
  omegaBinaryHaarSeriesOperator_norm r38BinaryArity_pos H

theorem r38_omegaBinaryHaarSeriesUnit_norm
     (H : TreeN) :
    (omegaHaarWeightedForm _ r38BinaryArity_pos).sq (omegaBinaryHaarSeriesPot (fun _ => 𝟙) H) = natCast H :=
  omegaBinaryHaarSeriesUnit_norm r38BinaryArity_pos H

theorem r38_omegaBinarySeriesLayer_form_cross
    (a : TreeN → QStar) (n : TreeN) (p : Energy.FinPot (TreeN.succ TreeN.one))
    (h : Energy.VanishFrom p.fn (TreeN.succ n)) :
    (omegaHaarFormNorm _ r38BinaryArity_pos r38BinaryArity_form_nonneg).form p (omegaBinaryHaarSeriesLayer a n) = 𝟘 :=
  omegaBinarySeriesLayer_form_cross r38BinaryArity_pos r38BinaryArity_form_nonneg a n p h

theorem r38_omegaBinarySeriesLayer_weighted_cross
    (a : TreeN → QStar) (n : TreeN) (p : Energy.FinPot (TreeN.succ TreeN.one))
    (h : Energy.VanishFrom p.fn (TreeN.succ n)) :
    (omegaHaarWeightedForm _ r38BinaryArity_pos).form p (omegaBinaryHaarSeriesLayer a n) = 𝟘 :=
  omegaBinarySeriesLayer_weighted_cross r38BinaryArity_pos a n p h

theorem r38_omegaBinarySlowBoundaryWitness_balanced
     :
    OmegaHaarTrackedBoundary (TreeN.succ TreeN.one) r38BinaryArity_pos (omegaBinarySlowBoundaryWitness r38BinaryArity_pos) :=
  omegaBinarySlowBoundaryWitness_balanced r38BinaryArity_pos

theorem r38_omegaBinarySlowBoundaryWitness_cut
     (H : TreeN) :
    omegaHaarDepthCut r38BinaryArity_pos H (omegaBinarySlowBoundaryWitness r38BinaryArity_pos) =
      Energy.embed (omegaHaarWeightedForm _ r38BinaryArity_pos) (omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude H) :=
  omegaBinarySlowBoundaryWitness_cut r38BinaryArity_pos H

theorem r38_omegaBinarySlowBoundaryWitness_not_form
    :
    ¬ OmegaHaarTrackedFormDomain r38BinaryArity_pos r38BinaryArity_form_nonneg (omegaBinarySlowBoundaryWitness r38BinaryArity_pos) :=
  omegaBinarySlowBoundaryWitness_not_form r38BinaryArity_pos r38BinaryArity_form_nonneg

theorem r38_omegaBinarySlowLayer_boundary_upper
     (n : TreeN) :
    (omegaHaarWeightedForm _ r38BinaryArity_pos).sq (omegaBinaryHaarSeriesLayer omegaBinarySlowAmplitude n) ≤ eps n + eps n :=
  omegaBinarySlowLayer_boundary_upper r38BinaryArity_pos n

theorem r38_omegaBinarySlowLayer_form_lower
    (n : TreeN) :
    𝟙 ≤ (omegaHaarFormNorm _ r38BinaryArity_pos r38BinaryArity_form_nonneg).sq (omegaBinaryHaarSeriesLayer omegaBinarySlowAmplitude n) :=
  omegaBinarySlowLayer_form_lower r38BinaryArity_pos r38BinaryArity_form_nonneg n

theorem r38_omegaBinarySlowSeries_form_lower
    (H : TreeN) :
    natCast H ≤ (omegaHaarFormNorm _ r38BinaryArity_pos r38BinaryArity_form_nonneg).sq (omegaBinaryHaarSeriesPot omegaBinarySlowAmplitude H) :=
  omegaBinarySlowSeries_form_lower r38BinaryArity_pos r38BinaryArity_form_nonneg H

theorem r38FiniteResponse_without_split
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (g : OmegaNode TreeN.zero → QStar) :
    ∃ U E, OmegaFiniteFreeResponse vs g U E :=
  omegaFiniteFreeResponse_exists_independent anchor vs ha g

def r38CoMovingMove_zero (v : OmegaNode TreeN.zero) : OmegaCoMovingMove where
  vertex := v
  children := []
  distinct := by trivial
  amount := 𝟘

def r38TerminalInsertion_refl (a : OmegaNode TreeN.zero) : OmegaTerminalInsertion a where
  original := omegaTerminalSingleton a
  added := a

def r38ForwardRay_constant (b : TreeN) (axis : Child b) : ForwardRay b axis where
  start := Node.spine TreeZ.zeroZ
  symbols := fun _ => axis

def r38RepresentedDual_zero (vs : List (OmegaNode TreeN.zero)) :
    OmegaRepresentedResponseDual vs where
  source := omegaRelativeBoundaryClass vs (fun _ => 𝟘)

def r38T4CarrierEquivalence_identity : OmegaT4CarrierEquivalence (CV four) where
  toLocal := fun x => x
  fromLocal := fun x => x
  from_to := fun _ => rfl
  to_from := fun _ => rfl

def r38Marking_singleton (c : TreeN) : r173Marking c where
  left := [c]
  right := [c]
  left_nodup := by
    constructor
    · intro h
      exact h.elim
    · trivial
  right_nodup := by
    constructor
    · intro h
      exact h.elim
    · trivial
  marked := Or.inl rfl
  left_pos := TreeN.zero_lt_succ TreeN.zero
  right_pos := TreeN.zero_lt_succ TreeN.zero

end Rootless
end LocalStar

namespace LocalGlobalBridge

universe u

def r38GraphIdentity (L : Type u) (edge : L → L → Prop) :
    ReversibleGraphMap L L edge edge where
  toGlobal := fun x => x
  toLocal := fun x => x
  preservesGlobal := fun h => h
  preservesLocal := fun h => h
  leftInverse := fun _ => rfl
  rightInverse := fun _ => rfl

end LocalGlobalBridge

namespace LocalStar
namespace Cliff

def r38LinS_identity : LinS where
  fn := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

end Cliff
end LocalStar

namespace LocalStar
namespace PLie

theorem r38ActualBivector_without_coordinate_premise : b22ActualResponseBivGoal :=
  b22_actual_response_biv

end PLie
end LocalStar

namespace LocalStar
namespace Scalar

def r38SearchPt_const_true : SearchPt (fun _ : TreeN => true) where
  pt := TreeN.zero
  acc := acc_of_true (fun _ : TreeN => true) TreeN.zero TreeN.zero rfl

end Scalar
end LocalStar

namespace TreeR

def r38RPosW_one : RPosW (mkR (constSeq (𝟙 : QStar))) where
  rep := constSeq 𝟙
  eq := rfl
  wit := ⟨epsIndex (𝟙 : QStar), TreeN.zero,
    fun _ _ => TOField.le_of_lt (eps_epsIndex_lt (TOField.zero_lt_one (K := QStar)))⟩

end TreeR
