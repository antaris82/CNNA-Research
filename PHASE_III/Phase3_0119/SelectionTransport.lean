import RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation
import Rootless_Global.G551HaarCompletionReminimization
import Phase3_0100.GlobalCommutant
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

local notation "O" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "tau" => omegaTranslate TreeN.zero
local notation "pin" => OmegaPinnedRealEnergyCarrier
local notation "C" => OmegaHaarNamedEnergyCauchy
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "V" => omegaHaarNamedEnergyCompletion_pinned

theorem p3sel_real_energy_pull (t : TreeZ) (U : O → TreeR QStar) (F : List E) :
    omegaRealEnergyOn (fun v => U (tau t v)) F =
      omegaRealEnergyOn U (mapL (omegaTranslateEdge TreeN.zero t) F) := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    have h : omegaRealEdgeDrop (fun v => U (tau t v)) e =
        omegaRealEdgeDrop U (omegaTranslateEdge TreeN.zero t e) := by
      obtain ⟨v,c⟩ := e
      unfold omegaRealEdgeDrop omegaTranslateEdge
      change U (tau t v) + -U (tau t (omegaStep TreeN.zero v c)) =
        U (tau t v) + -U (omegaStep TreeN.zero (tau t v) c)
      rw [omegaTranslate_step]
    change omegaRealEdgeCost (fun v => U (tau t v)) e + omegaRealEnergyOn (fun v => U (tau t v)) F =
      omegaRealEdgeCost U (omegaTranslateEdge TreeN.zero t e) +
        omegaRealEnergyOn U (mapL (omegaTranslateEdge TreeN.zero t) F)
    unfold omegaRealEdgeCost
    rw [h,ih]

def p3selPullPinned (t : TreeZ) (p : O) (X : pin p) : pin (tau (-t) p) where
  potential := fun v => X.potential (tau t v)
  gauge := by rw [omegaTranslate_rightInverse, X.gauge]
  finiteEnergy := by
    obtain ⟨M,hM⟩ := X.finiteEnergy
    refine ⟨M,?_⟩
    intro F hF
    rw [p3sel_real_energy_pull t X.potential F]
    exact hM _ (omegaNodup_mapL_inj _ (omegaTranslateEdge_injective TreeN.zero t) F hF)

def p3selPullNamedStage (t : TreeZ) (a : OmegaHaarNamedStage) : OmegaHaarNamedStage :=
  ⟨r237TranslateAnchor (-t) a.index,a.stage,a.form,a.represents⟩

theorem p3sel_stage_potential_pull (t : TreeZ) (a : OmegaHaarAnchorIndex)
    (X : OmegaHaarBalancedStage a.b) (v : O) :
    omegaHaarStagePotential (tau (-t) a.root) a.b X v =
      omegaHaarStagePotential a.root a.b X (tau t v) := by
  calc
    _ = omegaHaarStagePotential (tau (-t) a.root) a.b X (tau (-t) (tau t v)) := by
      rw [omegaTranslate_inverse]
    _ = _ := r237_translate_realLift (-t) a.b a.root (tau t v) _ _ _ _ _ X.val

theorem p3sel_stage_pinned_pull_at (t : TreeZ) (p : O) (a : OmegaHaarNamedStage) (v : O) :
    (omegaHaarNamedStage_pinned (tau (-t) p) (p3selPullNamedStage t a)).potential v =
      (omegaHaarNamedStage_pinned p a).potential (tau t v) := by
  change omegaHaarStagePotential (tau (-t) a.index.root) a.index.b a.stage v +
      -omegaHaarStagePotential (tau (-t) a.index.root) a.index.b a.stage (tau (-t) p) =
    omegaHaarStagePotential a.index.root a.index.b a.stage (tau t v) +
      -omegaHaarStagePotential a.index.root a.index.b a.stage p
  rw [p3sel_stage_potential_pull,p3sel_stage_potential_pull,omegaTranslate_rightInverse]

def p3selPullCauchy (t : TreeZ) (p : O) (A : C p) : C (tau (-t) p) where
  stage := fun n => p3selPullNamedStage t (A.stage n)
  modulus := A.modulus
  cauchy := by
    intro k n m hn hm F hF
    change omegaRealEnergyOn (fun v =>
      (omegaHaarNamedStage_pinned (tau (-t) p) (p3selPullNamedStage t (A.stage n))).potential v +
        -(omegaHaarNamedStage_pinned (tau (-t) p) (p3selPullNamedStage t (A.stage m))).potential v) F ≤ _
    simp only [p3sel_stage_pinned_pull_at]
    rw [p3sel_real_energy_pull t (fun v => (omegaHaarNamedStage_pinned p (A.stage n)).potential v + -(omegaHaarNamedStage_pinned p (A.stage m)).potential v) F]
    exact A.cauchy k n m hn hm _ (omegaNodup_mapL_inj _ (omegaTranslateEdge_injective TreeN.zero t) F hF)

theorem p3sel_cauchy_equiv_pull (t : TreeZ) (p : O) (A B : C p)
    (h : OmegaHaarNamedEnergyEquivalent p A B) :
    OmegaHaarNamedEnergyEquivalent (tau (-t) p) (p3selPullCauchy t p A) (p3selPullCauchy t p B) := by
  intro k
  obtain ⟨n,hn⟩ := h k
  refine ⟨n,?_⟩
  intro m hm F hF
  change omegaRealEnergyOn (fun v =>
    (omegaHaarNamedStage_pinned (tau (-t) p) (p3selPullNamedStage t (A.stage m))).potential v +
      -(omegaHaarNamedStage_pinned (tau (-t) p) (p3selPullNamedStage t (B.stage m))).potential v) F ≤ _
  simp only [p3sel_stage_pinned_pull_at]
  rw [p3sel_real_energy_pull t (fun v => (omegaHaarNamedStage_pinned p (A.stage m)).potential v + -(omegaHaarNamedStage_pinned p (B.stage m)).potential v) F]
  exact hn m hm _ (omegaNodup_mapL_inj _ (omegaTranslateEdge_injective TreeN.zero t) F hF)

def p3selPullCompletion (t : TreeZ) (p : O) : H p → H (tau (-t) p) :=
  Quotient.lift (fun A => omegaHaarNamedEnergy_class _ (p3selPullCauchy t p A))
    (fun A B h => Quotient.sound (p3sel_cauchy_equiv_pull t p A B h))

theorem p3sel_limit_pull (t : TreeZ) (p : O) (A : C p) :
    omegaHaarNamedEnergyLimit (tau (-t) p) (p3selPullCauchy t p A) =
      p3selPullPinned t p (omegaHaarNamedEnergyLimit p A) := by
  apply omegaHaarNamedEnergyLimit_unique
  intro k
  obtain ⟨n,hn⟩ := omegaHaarNamedEnergyLimit_strong p A k
  refine ⟨n,?_⟩
  intro m hm F hF
  change omegaRealEnergyOn (fun v =>
    (omegaHaarNamedEnergyLimit p A).potential (tau t v) +
      -(omegaHaarNamedStage_pinned (tau (-t) p) (p3selPullNamedStage t (A.stage m))).potential v) F ≤ _
  simp only [p3sel_stage_pinned_pull_at]
  rw [p3sel_real_energy_pull t (fun v => (omegaHaarNamedEnergyLimit p A).potential v + -(omegaHaarNamedStage_pinned p (A.stage m)).potential v) F]
  exact hn m hm _ (omegaNodup_mapL_inj _ (omegaTranslateEdge_injective TreeN.zero t) F hF)

theorem p3sel_completion_pull_pinned (t : TreeZ) (p : O) (A : H p) :
    V (tau (-t) p) (p3selPullCompletion t p A) = p3selPullPinned t p (V p A) := by
  induction A using Quotient.ind with
  | _ X => exact p3sel_limit_pull t p X

theorem p3sel_pull_rebase_at (t : TreeZ) (p a v : O) (X : pin p) :
    (omegaPinnedRealRebase (p3selPullPinned t p X) (tau (-t) a)).potential v =
      (omegaPinnedRealRebase X a).potential (tau t v) := by
  change X.potential (tau t v) + -X.potential (tau t (tau (-t) a)) =
    X.potential (tau t v) + -X.potential a
  rw [omegaTranslate_rightInverse]

theorem p3sel_sector_trace_pull (t : TreeZ) (p : O) (a : OmegaHaarAnchorIndex) (X : pin p)
    (x : OmegaHaarBalancedStage a.b)
    (h : OmegaHaarStageTrace a.root a.b (omegaPinnedRealRebase X a.root).potential x) :
    OmegaHaarStageTrace (tau (-t) a.root) a.b
      (omegaPinnedRealRebase (p3selPullPinned t p X) (tau (-t) a.root)).potential x := by
  intro k
  obtain ⟨n,hn⟩ := h k
  refine ⟨n,?_⟩
  intro j hj
  obtain ⟨f,hf,he⟩ := hn j hj
  refine ⟨f,hf,?_⟩
  have eq (w : Word (Child (TreeN.succ (TreeN.succ a.b)))) :
      (omegaPinnedRealRebase (p3selPullPinned t p X) (tau (-t) a.root)).potential
        (omegaSelectedWordNode TreeN.zero (tau (-t) a.root) w) =
        (omegaPinnedRealRebase X a.root).potential (omegaSelectedWordNode TreeN.zero a.root w) := by
    rw [p3sel_pull_rebase_at, r237_translate_selected,omegaTranslate_rightInverse]
  simp only [eq]
  exact he

theorem p3sel_projection_pull_covariant (t : TreeZ) (p : O) (a : OmegaHaarAnchorIndex) (A : H p) :
    p3selPullCompletion t p (omegaHaarCompletion_reminimize p a A) =
      omegaHaarCompletion_reminimize (tau (-t) p) (r237TranslateAnchor (-t) a) (p3selPullCompletion t p A) := by
  let a' := r237TranslateAnchor (-t) a
  let A' := p3selPullCompletion t p A
  have h := p3sel_sector_trace_pull t p a (V p A) _ (omegaHaarCompletion_sectorStage_trace p a A)
  have ht := omegaHaarCompletion_sectorStage_trace (tau (-t) p) a' A'
  have ht' : V (tau (-t) p) A' = p3selPullPinned t p (V p A) := p3sel_completion_pull_pinned t p A
  have he : omegaHaarCompletion_sectorStage (tau (-t) p) a' A' = omegaHaarCompletion_sectorStage p a A := by
    rw [ht'] at ht
    exact omegaHaarStageTrace_unique a' _ _ _ ht h
  apply omegaHaarNamedEnergyCompletion_pinned_injective (tau (-t) p)
  rw [p3sel_completion_pull_pinned,omegaHaarCompletion_reminimize_pinned,omegaHaarCompletion_reminimize_pinned]
  change p3selPullPinned t p (omegaHaarGlobalUnion_pinned p
    (omegaHaarGlobalUnion_include a (omegaHaarCompletion_sectorStage p a A))) =
    omegaHaarGlobalUnion_pinned (tau (-t) p) (omegaHaarGlobalUnion_include a'
      (omegaHaarCompletion_sectorStage (tau (-t) p) a' A'))
  rw [he]
  apply omegaPinnedReal_ext
  intro v
  let x := omegaHaarCompletion_sectorStage p a A
  change omegaHaarStagePotential a.root a.b x (tau t v) +
      -omegaHaarStagePotential a.root a.b x p =
    omegaHaarStagePotential (tau (-t) a.root) a.b x v +
      -omegaHaarStagePotential (tau (-t) a.root) a.b x (tau (-t) p)
  rw [p3sel_stage_potential_pull,p3sel_stage_potential_pull,omegaTranslate_rightInverse]

theorem p3sel_edge_list_pull_inverse (t : TreeZ) (F : List E) :
    mapL (omegaTranslateEdge TreeN.zero t) (mapL (omegaTranslateEdge TreeN.zero (-t)) F) = F := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    obtain ⟨v,c⟩ := e
    change (tau t (tau (-t) v),c) ::
      mapL (omegaTranslateEdge TreeN.zero t) (mapL (omegaTranslateEdge TreeN.zero (-t)) F) =
      (v,c) :: F
    rw [omegaTranslate_rightInverse,ih]

theorem p3sel_pull_sample_set (t : TreeZ) (U : O → TreeR QStar) :
    OmegaRealSampleEnergySet (fun v => U (tau t v)) = OmegaRealSampleEnergySet U := by
  funext M
  apply propext
  constructor
  · rintro ⟨F,hF,h⟩
    exact ⟨mapL (omegaTranslateEdge TreeN.zero t) F,
      omegaNodup_mapL_inj _ (omegaTranslateEdge_injective TreeN.zero t) F hF,
      h.trans (p3sel_real_energy_pull t U F)⟩
  · rintro ⟨F,hF,h⟩
    refine ⟨mapL (omegaTranslateEdge TreeN.zero (-t)) F,
      omegaNodup_mapL_inj _ (omegaTranslateEdge_injective TreeN.zero (-t)) F hF,?_⟩
    rw [p3sel_real_energy_pull,p3sel_edge_list_pull_inverse]
    exact h

theorem p3sel_pull_energy (t : TreeZ) (p : O) (A : H p) :
    omegaHaarCompletion_energy (tau (-t) p) (p3selPullCompletion t p A) =
      omegaHaarCompletion_energy p A := by
  have he := omegaHaarCompletion_energy_exact (tau (-t) p) (p3selPullCompletion t p A)
  rw [p3sel_completion_pull_pinned] at he
  change TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => (V p A).potential (tau t v))) _ at he
  rw [p3sel_pull_sample_set] at he
  exact TreeR.lub_unique he (omegaHaarCompletion_energy_exact p A)

theorem p3sel_pull_add (t : TreeZ) (p : O) (A B : H p) :
    p3selPullCompletion t p (omegaHaarCompletion_add p A B) =
      omegaHaarCompletion_add (tau (-t) p) (p3selPullCompletion t p A) (p3selPullCompletion t p B) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective (tau (-t) p)
  rw [p3sel_completion_pull_pinned,omegaHaarCompletion_add_pinned,
    omegaHaarCompletion_add_pinned,p3sel_completion_pull_pinned,p3sel_completion_pull_pinned]
  apply omegaPinnedReal_ext
  intro v
  rfl

theorem p3sel_pull_scale (t : TreeZ) (p : O) (s : TreeR QStar) (A : H p) :
    p3selPullCompletion t p (omegaHaarCompletion_scale p s A) =
      omegaHaarCompletion_scale (tau (-t) p) s (p3selPullCompletion t p A) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective (tau (-t) p)
  rw [p3sel_completion_pull_pinned,omegaHaarCompletion_scale_pinned,
    omegaHaarCompletion_scale_pinned,p3sel_completion_pull_pinned]
  apply omegaPinnedReal_ext
  intro v
  rfl

theorem p3sel_pull_pair (t : TreeZ) (p : O) (A B : H p) :
    omegaHaarCompletion_pair (tau (-t) p) (p3selPullCompletion t p A) (p3selPullCompletion t p B) =
      omegaHaarCompletion_pair p A B := by
  unfold omegaHaarCompletion_pair
  rw [← p3sel_pull_add,p3sel_pull_energy,p3sel_pull_energy,p3sel_pull_energy]

def p3selTransport (t : TreeZ) (p : O) (A : H p) : H p :=
  omegaHaarCompletion_rebase (tau (-t) p) p (p3selPullCompletion t p A)

theorem p3sel_transport_at (t : TreeZ) (p v : O) (A : H p) :
    (V p (p3selTransport t p A)).potential v =
      (V p A).potential (tau t v) + -(V p A).potential (tau t p) := by
  unfold p3selTransport
  rw [omegaHaarCompletion_rebase_pinned,p3sel_completion_pull_pinned]
  rfl

theorem p3sel_transport_inverse (t : TreeZ) (p : O) (A : H p) :
    p3selTransport (-t) p (p3selTransport t p A) = A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  rw [p3sel_transport_at,p3sel_transport_at,p3sel_transport_at,
    omegaTranslate_rightInverse,omegaTranslate_rightInverse,(V p A).gauge,
    zero_add,neg_neg,add_assoc,neg_add_cancel,add_zero]

theorem p3sel_transport_pair (t : TreeZ) (p : O) (A B : H p) :
    omegaHaarCompletion_pair p (p3selTransport t p A) (p3selTransport t p B) =
      omegaHaarCompletion_pair p A B := by
  unfold p3selTransport
  rw [r252_rebase_pair,p3sel_pull_pair]

theorem p3sel_transport_covariant (t : TreeZ) (p : O) (a : OmegaHaarAnchorIndex) (A : H p) :
    p3selTransport t p (omegaHaarCompletion_reminimize p a A) =
      omegaHaarCompletion_reminimize p (r237TranslateAnchor (-t) a) (p3selTransport t p A) := by
  unfold p3selTransport
  rw [p3sel_projection_pull_covariant,omegaHaarCompletion_reminimize_rebase]

theorem p3sel_translate_composition (s t : TreeZ) (v : O) :
    tau t (tau s v) = tau (s+t) v := by
  cases v with
  | spine z =>
    change OmegaNode.spine ((z+s)+t) = OmegaNode.spine (z+(s+t))
    rw [TreeZ.add_assoc']
  | side z c hc w =>
    change OmegaNode.side ((z+s)+t) c hc w = OmegaNode.side (z+(s+t)) c hc w
    rw [TreeZ.add_assoc']

theorem p3sel_transport_composition (s t : TreeZ) (p : O) (A : H p) :
    p3selTransport s p (p3selTransport t p A) = p3selTransport (s+t) p A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  rw [p3sel_transport_at,p3sel_transport_at,p3sel_transport_at,p3sel_transport_at,
    p3sel_translate_composition,p3sel_translate_composition,add_sub_add_right]

theorem p3sel_transport_right_inverse (t : TreeZ) (p : O) (A : H p) :
    p3selTransport t p (p3selTransport (-t) p A) = A := by
  have h := p3sel_transport_inverse (-t) p A
  rw [neg_neg] at h
  exact h

theorem p3sel_transport_add (t : TreeZ) (p : O) (A B : H p) :
    p3selTransport t p (omegaHaarCompletion_add p A B) =
      omegaHaarCompletion_add p (p3selTransport t p A) (p3selTransport t p B) := by
  unfold p3selTransport
  rw [p3sel_pull_add,omegaHaarCompletion_rebase_add]

theorem p3sel_transport_scale (t : TreeZ) (p : O) (s : TreeR QStar) (A : H p) :
    p3selTransport t p (omegaHaarCompletion_scale p s A) =
      omegaHaarCompletion_scale p s (p3selTransport t p A) := by
  unfold p3selTransport
  rw [p3sel_pull_scale,omegaHaarCompletion_rebase_scale]

theorem p3sel_covariant_unique_scalar (t : TreeZ) (p : O) (F : H p → H p)
    (ha : ∀ X Y, F (omegaHaarCompletion_add p X Y) = omegaHaarCompletion_add p (F X) (F Y))
    (hs : ∀ s X, F (omegaHaarCompletion_scale p s X) = omegaHaarCompletion_scale p s (F X))
    (hc : ∀ a X, F (omegaHaarCompletion_reminimize p a X) =
      omegaHaarCompletion_reminimize p (r237TranslateAnchor (-t) a) (F X))
    (hi : ∀ X Y, omegaHaarCompletion_pair p (F X) (F Y) = omegaHaarCompletion_pair p X Y) :
    ∃ c : TreeR QStar, c*c = 𝟙 ∧
      ∀ X, F X = omegaHaarCompletion_scale p c (p3selTransport t p X) := by
  let G := fun X => p3selTransport (-t) p (F X)
  have hc' : R181SectorCommutant p G := by
    intro a X
    have hh : r237TranslateAnchor (-(-t)) (r237TranslateAnchor (-t) a) = a := by
      rw [neg_neg]
      obtain ⟨v,b⟩ := a
      change (⟨tau t (tau (-t) v),b⟩ : OmegaHaarAnchorIndex) = ⟨v,b⟩
      rw [omegaTranslate_rightInverse]
    change p3selTransport (-t) p (F (omegaHaarCompletion_reminimize p a X)) = _
    rw [hc,p3sel_transport_covariant,hh]
  have ha' (X Y : H p) : G (omegaHaarCompletion_add p X Y) =
      omegaHaarCompletion_add p (G X) (G Y) := by
    unfold G
    rw [ha,p3sel_transport_add]
  have hs' (s : TreeR QStar) (X : H p) : G (omegaHaarCompletion_scale p s X) =
      omegaHaarCompletion_scale p s (G X) := by
    unfold G
    rw [hs,p3sel_transport_scale]
  let c := p3cxAnchorScalar p G ⟨p,TreeN.zero⟩
  have he (X : H p) : F X = omegaHaarCompletion_scale p c (p3selTransport t p X) := by
    have h := congrArg (p3selTransport t p) (p3cx_global_real_commutant_scalar p G hc' ha' hs' X)
    change p3selTransport t p (p3selTransport (-t) p (F X)) =
      p3selTransport t p (omegaHaarCompletion_scale p c X) at h
    rw [p3sel_transport_right_inverse,p3sel_transport_scale] at h
    exact h
  let a : OmegaHaarAnchorIndex := ⟨p,TreeN.zero⟩
  let j : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
  let u := p3cxEtaAt p a [j]
  have hu : omegaHaarCompletion_pair p u u = 𝟙 := p3cx_eta_at_root_unit p a j
  have h := hi u u
  rw [he u,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    p3sel_transport_pair,hu,mul_one] at h
  exact ⟨c,h,he⟩

theorem p3sel_transport_moving_read (t : TreeZ) (p : O) (r : OmegaHaarAnchorIndex) (X : H p) :
    omegaHaarCompletion_pair p (p3selTransport t p X)
      (omegaHaarCompletion_reminimize p (r237TranslateAnchor (-t) r) (p3selTransport t p X)) =
      omegaHaarCompletion_pair p X (omegaHaarCompletion_reminimize p r X) := by
  rw [← p3sel_transport_covariant,p3sel_transport_pair]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3sel_real_energy_pull
#print axioms LocalStar.Rootless.p3sel_stage_potential_pull
#print axioms LocalStar.Rootless.p3sel_stage_pinned_pull_at
#print axioms LocalStar.Rootless.p3sel_cauchy_equiv_pull
#print axioms LocalStar.Rootless.p3sel_limit_pull
#print axioms LocalStar.Rootless.p3sel_completion_pull_pinned
#print axioms LocalStar.Rootless.p3sel_pull_rebase_at
#print axioms LocalStar.Rootless.p3sel_sector_trace_pull
#print axioms LocalStar.Rootless.p3sel_projection_pull_covariant
#print axioms LocalStar.Rootless.p3sel_edge_list_pull_inverse
#print axioms LocalStar.Rootless.p3sel_pull_sample_set
#print axioms LocalStar.Rootless.p3sel_pull_energy
#print axioms LocalStar.Rootless.p3sel_pull_add
#print axioms LocalStar.Rootless.p3sel_pull_scale
#print axioms LocalStar.Rootless.p3sel_pull_pair
#print axioms LocalStar.Rootless.p3sel_transport_at
#print axioms LocalStar.Rootless.p3sel_transport_inverse
#print axioms LocalStar.Rootless.p3sel_transport_pair
#print axioms LocalStar.Rootless.p3sel_transport_covariant
#print axioms LocalStar.Rootless.p3sel_translate_composition
#print axioms LocalStar.Rootless.p3sel_transport_composition
#print axioms LocalStar.Rootless.p3sel_transport_right_inverse
#print axioms LocalStar.Rootless.p3sel_transport_add
#print axioms LocalStar.Rootless.p3sel_transport_scale
#print axioms LocalStar.Rootless.p3sel_covariant_unique_scalar
#print axioms LocalStar.Rootless.p3sel_transport_moving_read

#print axioms LocalStar.Rootless.p3selPullPinned
#print axioms LocalStar.Rootless.p3selPullNamedStage
#print axioms LocalStar.Rootless.p3selPullCauchy
#print axioms LocalStar.Rootless.p3selPullCompletion
#print axioms LocalStar.Rootless.p3selTransport
