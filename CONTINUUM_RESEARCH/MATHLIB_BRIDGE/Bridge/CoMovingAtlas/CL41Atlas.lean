import Phase3_0212.CL41Native
import Dynamics.NullSectorTask30.OrdinaryFrameSideInstance
import Dynamics.NullSectorTask31.FrameFamilyRealization
import Dynamics.NullSectorTask31.ExistenceClassification
-- CL-41 (claim 658321d3daf34df58ad934b994226c83): accepted candidate file candidates/CL-41/658321d3daf34df58ad934b994226c83/CL41Atlas.lean, body verbatim; integrated as comparison module Bridge.CoMovingAtlas.CL41Atlas.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless
open NullSectorTask26 NullSectorTask27 NullSectorTask28 NullSectorTask29 NullSectorTask30
open NullSectorTask31

noncomputable section

namespace CL41

abbrev Index : Type := TreeZ

instance : TopologicalSpace Index := ⊥
instance : DiscreteTopology Index := ⟨rfl⟩

def orbitBase : MetricOrientedRankThreeFamily Index (fun _ : Index => Model) where
  rank_three := fun _ => model_rank_three
  orient := fun _ => modelOrient

def coTriv (U : Set Index) : orbitBase.LocalFibreTriv U where
  iso := fun _ => LinearIsometryEquiv.refl ℝ Model
  orientation_preserving := fun _ => isOrientationPreserving_refl modelOrient

theorem coOverlap (U : Index → Set Index) (i j : Index) :
    ContinuousOn (ovMap (C := fun _ : Index => Model) (M := Model)
      U (fun k b => fibreChart (coTriv (U k)) b) i j)
      {p : ↥(U i) × Model | (p.1 : Index) ∈ U j} := by
  refine continuous_snd.continuousOn.congr ?_
  intro p hp
  exact ovMap_apply (C := fun _ : Index => Model) (M := Model)
    (U := U) (chart := fun k b => fibreChart (coTriv (U k)) b) (i := i) (j := j) p hp

def orbitAtlas (U : Index → Set Index) (hU : ∀ i, IsOpen (U i)) (hcov : ∀ t, ∃ i, t ∈ U i) :
    TopologicalFrameFamily Index (fun _ : Index => Model) Index where
  family := orbitBase
  atlas :=
    { U := U
      isOpen_U := hU
      cover := hcov
      triv := fun i => coTriv (U i)
      continuousOn_overlap := coOverlap U }

theorem orbit_transition (U : Index → Set Index) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ t, ∃ i, t ∈ U i) (i j : Index)
    (p : ↥((orbitAtlas U hU hcov).cover i ∩ (orbitAtlas U hU hcov).cover j)) :
    (orbitAtlas U hU hcov).transition i j p = 1 := by
  refine Subtype.ext (LinearIsometryEquiv.ext fun x => ?_)
  rfl

theorem orbit_liftable (U : Index → Set Index) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ t, ∃ i, t ∈ U i) :
    InternalLiftable ModelBridge.modelInternalProjection (task27TransitionSystem (orbitAtlas U hU hcov)) :=
  internalLiftable_of_transitions_trivial (orbit_transition U hU hcov)

theorem orbit_neutral (U : Index → Set Index) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ t, ∃ i, t ∈ U i) :
    IsNeutralGlobalKernelDefect ModelBridge.modelInternalProjection
      (task27TransitionSystem (orbitAtlas U hU hcov)) :=
  internalLiftable_iff_globalKernelDefect_neutral.1 (orbit_liftable U hU hcov)

def overlapCover (s : Index) : Set Index := {t | t = s ∨ (t : TreeZ) = (s : TreeZ) + TreeZ.oneZ}

theorem overlap_open (s : Index) : IsOpen (overlapCover s) := isOpen_discrete _

theorem overlap_covers (t : Index) : ∃ s, t ∈ overlapCover s := ⟨t,Or.inl rfl⟩

def concreteAtlas := orbitAtlas overlapCover overlap_open overlap_covers

theorem concrete_neutral :
    IsNeutralGlobalKernelDefect ModelBridge.modelInternalProjection
      (task27TransitionSystem concreteAtlas) :=
  orbit_neutral overlapCover overlap_open overlap_covers

theorem concrete_global :
    letI := concreteAtlas.frameTopology
    ∃ (X : Type) (_ : TopologicalSpace X)
      (Q : GluedInternalFrameSystem ModelBridge.modelInternalProjection
        (task27TransitionSystem concreteAtlas) task27FrameModel (task27FrameSide concreteAtlas) X),
      Function.Surjective Q.toFrame ∧
      (Nat.card ModelBridge.modelInternalProjection.Ker = 2 →
        ∀ y, Nat.card {x : X // Q.toFrame x = y} = 2) := by
  let := concreteAtlas.frameTopology
  obtain ⟨X, hX, Q, hsurj, _, _, _, hcard⟩ :=
    neutralDefect_constructs_globalTwofoldInternalFrameLift
      (task27FrameSide concreteAtlas) concrete_neutral
  exact ⟨X, hX, Q, hsurj, hcard⟩

def badGauge (i : Bool) (x : ↥GvisModel) : ↥GvisModel :=
  if i then x else 1

theorem bad_is_visible_coboundary (i j : Bool) (x : ↥GvisModel) :
    Examples.badTrans i j x = badGauge j x * (badGauge i x)⁻¹ := by
  cases i <;> cases j <;>
    simp only [badGauge,Bool.false_eq_true,ite_false,ite_true,Examples.badTrans_self,
      Examples.badTrans_ft,Examples.badTrans_tf,inv_one,one_mul,mul_one,mul_inv_cancel]

theorem fixed_bad_still_not_liftable : ¬ OrdinaryInternalLiftable Examples.badSystem :=
  Examples.badSystem_not_internalLiftable

end CL41
