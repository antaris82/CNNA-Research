import Phase3_0137.BranchingResolution
import Phase3_0053.FiniteDensity
import Rootless_Global.G336ExplicitEdgeExhaustion
-- CL-22 (claim efdb8b846c3b405d86f592cf09dca34d): accepted candidate CompletedBranching.lean, body verbatim.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

inductive CL22Dir where
  | child
  | back

def cl22Opp : CL22Dir → CL22Dir
  | .child => .back
  | .back => .child

def cl22Active (c : TreeN) : CL22Dir → p3emEdge → Bool
  | .child, e => decide (e.2 = c)
  | .back, _ => true

def cl22Read (c : TreeN) : CL22Dir → p3emEdge → p3emEdge
  | .child, e => p3emParentEdge e
  | .back, e => p3emChildEdge c e

def cl22Transport (c : TreeN) (d : CL22Dir)
    (f : p3emEdge → TreeR QStar) (e : p3emEdge) : TreeR QStar :=
  if cl22Active c d e then f (cl22Read c d e) else 𝟘

def cl22Cut (c : TreeN) (d : CL22Dir) : List p3emEdge → List p3emEdge
  | [] => []
  | e :: F => if cl22Active c d e then cl22Read c d e :: cl22Cut c d F else cl22Cut c d F

private theorem cl22_opp_opp (d : CL22Dir) : cl22Opp (cl22Opp d) = d := by cases d <;> rfl

private theorem cl22_inverse (c : TreeN) (d : CL22Dir) (e : p3emEdge)
    (h : cl22Active c d e = true) :
    cl22Active c (cl22Opp d) (cl22Read c d e) = true ∧
      cl22Read c (cl22Opp d) (cl22Read c d e) = e := by
  cases d
  · have he : e.2 = c := of_decide_eq_true h
    exact ⟨rfl, (congrArg (fun b => p3emChildEdge b (p3emParentEdge e)) he.symm).trans
      (p3em_child_parent e)⟩
  · exact ⟨decide_eq_true (show (p3emChildEdge c e).2 = c from rfl),p3em_parent_child c e⟩

private theorem cl22_cut_mem (c : TreeN) (d : CL22Dir) (F : List p3emEdge) (v : p3emEdge) :
    InL v (cl22Cut c d F) ↔
      ∃ e, InL e F ∧ cl22Active c d e = true ∧ cl22Read c d e = v := by
  induction F with
  | nil =>
    constructor
    · exact False.elim
    · rintro ⟨e,he,_,_⟩
      exact he
  | cons e F ih =>
    cases h : cl22Active c d e
    · simp only [cl22Cut,h,Bool.false_eq_true,ite_false,ih]
      constructor
      · rintro ⟨f,hf,ha,hr⟩
        exact ⟨f,Or.inr hf,ha,hr⟩
      · rintro ⟨f,hf,ha,hr⟩
        rcases hf with he | ht
        · rw [he,h] at ha
          contradiction
        · exact ⟨f,ht,ha,hr⟩
    · simp only [cl22Cut,h,ite_true]
      constructor
      · intro hv
        rcases hv with he | ht
        · exact ⟨e,Or.inl rfl,h,he.symm⟩
        · obtain ⟨f,hf,ha,hr⟩ := ih.mp ht
          exact ⟨f,Or.inr hf,ha,hr⟩
      · rintro ⟨f,hf,ha,hr⟩
        rcases hf with he | ht
        · exact Or.inl (hr.symm.trans (congrArg (cl22Read c d) he))
        · exact Or.inr (ih.mpr ⟨f,ht,ha,hr⟩)

theorem cl22_cut_nodup (c : TreeN) (d : CL22Dir) (F : List p3emEdge)
    (hF : NodupL F) : NodupL (cl22Cut c d F) := by
  induction F with
  | nil => trivial
  | cons e F ih =>
    cases h : cl22Active c d e
    · simpa only [cl22Cut,h,Bool.false_eq_true,ite_false] using ih hF.2
    · simp only [cl22Cut,h,ite_true]
      refine ⟨?_,ih hF.2⟩
      intro he
      obtain ⟨f,hf,hfa,hfr⟩ := (cl22_cut_mem c d F _).1 he
      have hh := congrArg (cl22Read c (cl22Opp d)) hfr
      rw [(cl22_inverse c d f hfa).2,(cl22_inverse c d e h).2] at hh
      exact hF.1 (hh ▸ hf)

theorem cl22_cut_target_iff (c : TreeN) (d : CL22Dir) (F : List p3emEdge) (e : p3emEdge) :
    InL e (cl22Cut c (cl22Opp d) F) ↔
      cl22Active c d e = true ∧ InL (cl22Read c d e) F := by
  constructor
  · intro h
    obtain ⟨f,hf,ha,he⟩ := (cl22_cut_mem c (cl22Opp d) F e).1 h
    have hh := cl22_inverse c (cl22Opp d) f ha
    rw [cl22_opp_opp,he] at hh
    exact ⟨hh.1,hh.2 ▸ hf⟩
  · rintro ⟨ha,hf⟩
    exact (cl22_cut_mem c (cl22Opp d) F e).2 ⟨_,hf,(cl22_inverse c d e ha).1,
      (cl22_inverse c d e ha).2⟩

private theorem cl22_sum_cut (c : TreeN) (d : CL22Dir) (F : List p3emEdge)
    (f : p3emEdge → TreeR QStar) :
    SComplex.sumRL F (cl22Transport c d f) = SComplex.sumRL (cl22Cut c d F) f := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    cases h : cl22Active c d e
    · simp only [cl22Transport, SComplex.sumRL, cl22Cut,h,Bool.false_eq_true,ite_false,zero_add] at ih ⊢
      exact ih
    · change cl22Transport c d f e + SComplex.sumRL F (cl22Transport c d f) = _
      rw [ih]
      simp only [cl22Transport,cl22Cut,h,ite_true,SComplex.sumRL]

def cl22Potential (p : OmegaNode TreeN.zero) (f : p3emEdge → TreeR QStar) :
    OmegaNode TreeN.zero → TreeR QStar :=
  omegaPinnedRealGradientLimitPotential p f

theorem cl22_potential_drop (p : OmegaNode TreeN.zero) (f : p3emEdge → TreeR QStar) (e : p3emEdge) :
    omegaRealEdgeDrop (cl22Potential p f) e = f e :=
  omegaPinnedRealGradientLimitPotential_edge (omegaNestedRealEdgeStage p (omegaExhaustionEdgeData f))
    f (omegaNestedRealStage_gradient_converges p (omegaExhaustionEdgeData f)) e

private theorem cl22_potential_gauge (p : OmegaNode TreeN.zero) (f : p3emEdge → TreeR QStar) :
    cl22Potential p f p = 𝟘 :=
  omegaPinnedRealGradientLimitPotential_gauge (omegaNestedRealEdgeStage p (omegaExhaustionEdgeData f))
    f (omegaNestedRealStage_gradient_converges p (omegaExhaustionEdgeData f))

def cl22MovedPotential (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (U : OmegaNode TreeN.zero → TreeR QStar) : OmegaNode TreeN.zero → TreeR QStar :=
  cl22Potential p (cl22Transport c d (omegaRealEdgeDrop U))

theorem cl22_moved_drop (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (U : OmegaNode TreeN.zero → TreeR QStar) (e : p3emEdge) :
    omegaRealEdgeDrop (cl22MovedPotential p c d U) e = cl22Transport c d (omegaRealEdgeDrop U) e :=
  cl22_potential_drop p _ e

theorem cl22_move_energy_on (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (U : OmegaNode TreeN.zero → TreeR QStar) (F : List p3emEdge) :
    omegaRealEnergyOn (cl22MovedPotential p c d U) F = omegaRealEnergyOn U (cl22Cut c d F) := by
  unfold omegaRealEnergyOn
  rw [← cl22_sum_cut c d F (omegaRealEdgeCost U)]
  apply SComplex.sumRL_congr
  intro e _
  unfold omegaRealEdgeCost
  rw [cl22_moved_drop]
  cases h : cl22Active c d e <;> simp only [cl22Transport,h,Bool.false_eq_true,ite_false,ite_true,zero_mul]

theorem cl22_move_exterior_on (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (U : OmegaNode TreeN.zero → TreeR QStar) (F G : List p3emEdge) :
    SComplex.sumRL G (omegaRealPrimitiveExteriorCost (cl22MovedPotential p c d U)
      (cl22Cut c (cl22Opp d) F)) =
      SComplex.sumRL (cl22Cut c d G) (omegaRealPrimitiveExteriorCost U F) := by
  rw [← cl22_sum_cut c d G (omegaRealPrimitiveExteriorCost U F)]
  apply SComplex.sumRL_congr
  intro e _
  unfold omegaRealPrimitiveExteriorCost omegaRealEdgeCost
  rw [cl22_moved_drop]
  cases h : cl22Active c d e
  · have hnot : ¬ InL e (cl22Cut c (cl22Opp d) F) := by
      intro hx
      have hn := ((cl22_cut_target_iff c d F e).1 hx).1
      rw [h] at hn
      contradiction
    simp only [cl22Transport,h,Bool.false_eq_true,ite_false,memB_false hnot,zero_mul]
  · have he : memB e (cl22Cut c (cl22Opp d) F) = memB (cl22Read c d e) F := by
      cases hm : memB (cl22Read c d e) F
      · rw [memB_false (fun hx => (memB_false_iff _ _).1 hm ((cl22_cut_target_iff c d F e).1 hx).2)]
      · rw [memB_true ((cl22_cut_target_iff c d F e).2 ⟨h,(memB_iff _ _).1 hm⟩)]
    simp only [cl22Transport,h,ite_true,he]

def cl22MovedCarrier (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (U : OmegaPinnedRealEnergyCarrier p) : OmegaPinnedRealEnergyCarrier p where
  potential := cl22MovedPotential p c d U.potential
  gauge := cl22_potential_gauge p _
  finiteEnergy := by
    obtain ⟨M,hM⟩ := U.finiteEnergy
    exact ⟨M,fun F hF => by rw [cl22_move_energy_on]; exact hM _ (cl22_cut_nodup c d F hF)⟩

def cl22MovedData (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (U : OmegaPinnedRealEnergyCarrier p) (D : OmegaPrimitiveTruncationData p U.potential) :
    OmegaPrimitiveTruncationData p (cl22MovedCarrier p c d U).potential where
  cuts := fun n => cl22Cut c (cl22Opp d) (D.cuts n)
  nodup := fun n => cl22_cut_nodup c (cl22Opp d) _ (D.nodup n)
  tail := by
    intro n G hG
    change SComplex.sumRL G (omegaRealPrimitiveExteriorCost (cl22MovedPotential p c d U.potential)
      (cl22Cut c (cl22Opp d) (D.cuts n))) ≤ _
    rw [cl22_move_exterior_on]
    exact D.tail n _ (cl22_cut_nodup c d G hG)
  anchorName := constSeq 𝟘
  anchorValue := by
    change TreeR.ofQ (𝟘 : QStar) = _
    rw [TreeR.ofQ_zero,(cl22MovedCarrier p c d U).gauge]
  edgeNames := fun n e => D.edgeNames n (cl22Read c d e)
  edgeValues := by
    intro n e he
    obtain ⟨ha,hs⟩ := (cl22_cut_target_iff c d (D.cuts n) e).1 he
    change TreeR.mkR (D.edgeNames n (cl22Read c d e)) =
      omegaRealEdgeDrop (cl22MovedPotential p c d U.potential) e
    rw [cl22_moved_drop,D.edgeValues n _ hs]
    simp only [cl22Transport,ha,ite_true]

def cl22Named (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (X : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedEnergyCauchy p :=
  let U := omegaHaarNamedEnergyLimit p X
  omegaHaarTruncationNamedSequence p (cl22MovedCarrier p c d U)
    (cl22MovedData p c d U (omegaHaarNamedEnergyLimit_truncation p X))

theorem cl22_named_limit (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (X : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergyLimit p (cl22Named p c d X) = cl22MovedCarrier p c d (omegaHaarNamedEnergyLimit p X) :=
  omegaHaarTruncationNamedSequence_limit p _ _

theorem cl22_named_respects (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    {X Y : OmegaHaarNamedEnergyCauchy p} (h : OmegaHaarNamedEnergyEquivalent p X Y) :
    OmegaHaarNamedEnergyEquivalent p (cl22Named p c d X) (cl22Named p c d Y) := by
  apply (omegaHaarNamedEnergyEquivalent_iff_limit p _ _).2
  rw [cl22_named_limit,cl22_named_limit,(omegaHaarNamedEnergyEquivalent_iff_limit p _ _).1 h]

def cl22Lift (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir) :
    OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (fun X => omegaHaarNamedEnergy_class p (cl22Named p c d X))
    (fun _ _ h => Quotient.sound (cl22_named_respects p c d h))

theorem cl22_lift_pinned (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarNamedEnergyCompletion_pinned p (cl22Lift p c d X) =
      cl22MovedCarrier p c d (omegaHaarNamedEnergyCompletion_pinned p X) := by
  induction X using Quotient.ind with
  | _ X => exact cl22_named_limit p c d X

theorem cl22_lift_coord (p : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (X : OmegaHaarNamedEnergyCompletion p) (e : p3emEdge) :
    r164EdgeCoord p (cl22Lift p c d X) e = cl22Transport c d (r164EdgeCoord p X) e := by
  rw [r164EdgeCoord_drop,cl22_lift_pinned]
  change omegaRealEdgeDrop (cl22MovedPotential p c d (omegaHaarNamedEnergyCompletion_pinned p X).potential) e = _
  rw [cl22_moved_drop]
  unfold cl22Transport
  rw [r164EdgeCoord_drop]

private theorem cl22_rebase_coord (p t : OmegaNode TreeN.zero)
    (X : OmegaHaarNamedEnergyCompletion p) (e : p3emEdge) :
    r164EdgeCoord t (omegaHaarCompletion_rebase p t X) e = r164EdgeCoord p X e := by
  rw [r164EdgeCoord_drop,omegaHaarCompletion_rebase_pinned,
    omegaPinnedRealRebase_edgeDrop,← r164EdgeCoord_drop]

theorem cl22_lift_rebase (p t : OmegaNode TreeN.zero) (c : TreeN) (d : CL22Dir)
    (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (cl22Lift p c d X) =
      cl22Lift t c d (omegaHaarCompletion_rebase p t X) := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_rebase_coord,cl22_lift_coord,cl22_lift_coord]
  unfold cl22Transport
  rw [cl22_rebase_coord]

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "C" => r164EdgeCoord p
local notation "E" => omegaHaarCompletion_energy p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => omegaHaarCompletion_add p
local notation "D" => omegaHaarCompletion_difference p
local notation "Z" => omegaHaarCompletion_zero p

abbrev cl22Child (c : TreeN) : H → H := cl22Lift p c .child
abbrev cl22Back (c : TreeN) : H → H := cl22Lift p c .back

theorem cl22_child_coord (c : TreeN) (X : H) (e : p3emEdge) :
    C (cl22Child p c X) e = if e.2 = c then C X (p3emParentEdge e) else 𝟘 := by
  rw [cl22_lift_coord]
  by_cases he : e.2 = c
  · simp only [cl22Transport,cl22Active,cl22Read,he,decide_true,ite_true]
  · simp only [cl22Transport,cl22Active,cl22Read,he,decide_false,Bool.false_eq_true,ite_false]

theorem cl22_back_coord (c : TreeN) (X : H) (e : p3emEdge) :
    C (cl22Back p c X) e = C X (p3emChildEdge c e) := by
  rw [cl22_lift_coord]
  rfl

theorem cl22_back_child (c : TreeN) (X : H) : cl22Back p c (cl22Child p c X) = X := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_back_coord,cl22_child_coord,
    ite_eq_left (show (p3emChildEdge c e).2 = c from rfl),p3em_parent_child]

theorem cl22_back_child_other (c d : TreeN) (h : d ≠ c) (X : H) :
    cl22Back p c (cl22Child p d X) = Z := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_back_coord,cl22_child_coord,
    ite_eq_right (show (p3emChildEdge c e).2 ≠ d from fun he => h he.symm)]
  exact (omegaHaarCompletion_pair_zero_left p _).symm

theorem cl22_child_back_coord (c : TreeN) (X : H) (e : p3emEdge) :
    C (cl22Child p c (cl22Back p c X)) e = if e.2 = c then C X e else 𝟘 := by
  rw [cl22_child_coord,cl22_back_coord]
  by_cases he : e.2 = c
  · rw [ite_eq_left he,ite_eq_left he,← he,p3em_child_parent]
  · rw [ite_eq_right he,ite_eq_right he]

theorem cl22_energy_le (c : TreeN) (d : CL22Dir) (X : H) : E (cl22Lift p c d X) ≤ E X := by
  apply (omegaHaarCompletion_energy_exact p _).2
  intro r hr
  obtain ⟨F,hF,rfl⟩ := hr
  rw [cl22_lift_pinned]
  change omegaRealEnergyOn (cl22MovedPotential p c d (omegaHaarNamedEnergyCompletion_pinned p X).potential) F ≤ _
  rw [cl22_move_energy_on]
  exact (omegaHaarCompletion_energy_exact p X).1 _ ⟨_,cl22_cut_nodup c d F hF,rfl⟩

theorem cl22_child_energy (c : TreeN) (X : H) : E (cl22Child p c X) = E X := by
  apply TreeR.le_antisymm (cl22_energy_le p c .child X)
  have h := cl22_energy_le p c .back (cl22Child p c X)
  change E (cl22Back p c (cl22Child p c X)) ≤ _ at h
  rw [cl22_back_child] at h
  exact h

theorem cl22_lift_add (c : TreeN) (d : CL22Dir) (X Y : H) :
    cl22Lift p c d (A X Y) = A (cl22Lift p c d X) (cl22Lift p c d Y) := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_lift_coord]
  change _ = B (A (cl22Lift p c d X) (cl22Lift p c d Y)) (r163EdgeUnit p e)
  rw [omegaHaarCompletion_pair_add_left]
  change _ = C (cl22Lift p c d X) e + C (cl22Lift p c d Y) e
  rw [cl22_lift_coord,cl22_lift_coord]
  cases h : cl22Active c d e
  · simp only [cl22Transport,h,Bool.false_eq_true,ite_false,add_zero]
  · simp only [cl22Transport,h,ite_true,r164EdgeCoord,omegaHaarCompletion_pair_add_left]

theorem cl22_lift_difference (c : TreeN) (d : CL22Dir) (X Y : H) :
    cl22Lift p c d (D X Y) = D (cl22Lift p c d X) (cl22Lift p c d Y) := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_lift_coord]
  change _ = B (D (cl22Lift p c d X) (cl22Lift p c d Y)) (r163EdgeUnit p e)
  rw [omegaHaarCompletion_pair_difference_left]
  change _ = C (cl22Lift p c d X) e + -C (cl22Lift p c d Y) e
  rw [cl22_lift_coord,cl22_lift_coord]
  cases h : cl22Active c d e
  · simp only [cl22Transport,h,Bool.false_eq_true,ite_false,neg_zero,add_zero]
  · simp only [cl22Transport,h,ite_true,r164EdgeCoord,omegaHaarCompletion_pair_difference_left]

theorem cl22_lift_scale (c : TreeN) (d : CL22Dir) (r : TreeR QStar) (X : H) :
    cl22Lift p c d (omegaHaarCompletion_scale p r X) =
      omegaHaarCompletion_scale p r (cl22Lift p c d X) := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_lift_coord]
  change _ = B (omegaHaarCompletion_scale p r (cl22Lift p c d X)) (r163EdgeUnit p e)
  rw [omegaHaarCompletion_pair_scale_left]
  change _ = r * C (cl22Lift p c d X) e
  rw [cl22_lift_coord]
  cases h : cl22Active c d e
  · simp only [cl22Transport,h,Bool.false_eq_true,ite_false,mul_zero]
  · simp only [cl22Transport,h,ite_true,r164EdgeCoord,omegaHaarCompletion_pair_scale_left]

theorem cl22_child_pair (c : TreeN) (X Y : H) :
    B (cl22Child p c X) (cl22Child p c Y) = B X Y := by
  unfold omegaHaarCompletion_pair
  rw [← cl22_lift_add p c .child,cl22_child_energy,cl22_child_energy,cl22_child_energy]

private theorem cl22_disjoint_pair (X Y : H) (h : ∀ e, C X e * C Y e = 𝟘) : B X Y = 𝟘 := by
  have hp := omegaHaarCompletion_pair_converges p X Y
  have he : (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n)
      (omegaHaarNamedEnergyCompletion_pinned p X).potential
      (omegaHaarNamedEnergyCompletion_pinned p Y).potential) = (fun _ : TreeN => 𝟘) := by
    funext n
    apply SComplex.sumRL_eq_zero
    intro e _
    rw [← r164EdgeCoord_drop,← r164EdgeCoord_drop]
    exact h e
  rw [he] at hp
  exact TreeR.limit_unique hp (omegaRealConverges_constant 𝟘)

theorem cl22_adjoint (c : TreeN) (X Y : H) :
    B (cl22Child p c X) Y = B X (cl22Back p c Y) := by
  have hz : B (cl22Child p c X) (D Y (cl22Child p c (cl22Back p c Y))) = 𝟘 := by
    apply cl22_disjoint_pair
    intro e
    by_cases he : e.2 = c
    · change _ * B (D Y (cl22Child p c (cl22Back p c Y))) (r163EdgeUnit p e) = _
      rw [omegaHaarCompletion_pair_difference_left]
      change _ * (C Y e + -C (cl22Child p c (cl22Back p c Y)) e) = _
      rw [cl22_child_back_coord,ite_eq_left he,add_neg_cancel,mul_zero]
    · rw [cl22_child_coord,ite_eq_right he,zero_mul]
  rw [omegaHaarCompletion_pair_difference_right,cl22_child_pair] at hz
  exact eq_of_add_neg_eq_zero hz

theorem cl22_cross (c d : TreeN) (h : d ≠ c) (X Y : H) :
    B (cl22Child p c X) (cl22Child p d Y) = 𝟘 := by
  apply cl22_disjoint_pair
  intro e
  by_cases he : e.2 = c
  · have hd : e.2 ≠ d := fun hd => h (hd.symm.trans he)
    rw [cl22_child_coord p d,ite_eq_right hd,mul_zero]
  · rw [cl22_child_coord p c,ite_eq_right he,zero_mul]

theorem cl22_child_finite (c : TreeN) (F : List p3emEdge) (a : p3emEdge → TreeR QStar) :
    cl22Child p c (r164EdgeSum p F a) = p3enFiniteChildSum p c F a := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_child_coord]
  by_cases he : e.2 = c
  · rw [ite_eq_left he]
    exact (p3eo_child_sum_on p c F a e he).symm
  · rw [ite_eq_right he]
    exact (p3eo_child_sum_off p c F a e he).symm

theorem cl22_back_finite (c : TreeN) (F : List p3emEdge) (a : p3emEdge → TreeR QStar) :
    cl22Back p c (r164EdgeSum p F a) = p3eoFiniteBack p c F a := by
  apply r164EdgeCoord_ext
  intro e
  rw [cl22_back_coord]
  exact (p3ep_finite_back_coord p c F a e).symm

theorem cl22_sqDist_le (c : TreeN) (d : CL22Dir) (X Y : H) :
    r73HaarSqDist p (cl22Lift p c d X) (cl22Lift p c d Y) ≤ r73HaarSqDist p X Y := by
  unfold r73HaarSqDist
  rw [← cl22_lift_difference]
  exact cl22_energy_le p c d _

theorem cl22_named_truncation_error (c : TreeN) (d : CL22Dir)
    (X : OmegaHaarNamedEnergyCauchy p) (k : TreeN) :
    r73HaarSqDist p (cl22Lift p c d (omegaHaarNamedEnergy_class p X))
      (cl22Lift p c d (r164EdgeProjection p ((omegaHaarNamedEnergyLimit_truncation p X).cuts k)
        (omegaHaarNamedEnergy_class p X))) ≤ TreeR.ofQ (eps (K := QStar) (TreeN.succ (k+k))) :=
  TreeR.le_trans (cl22_sqDist_le p c d _ _) (p3bc_named_density p X k)

def cl22Resolve (X : H) : List TreeN → H
  | [] => Z
  | c :: L => A (cl22Child p c (cl22Back p c X)) (cl22Resolve X L)

private theorem cl22_resolve_coord_sum (X : H) (L : List TreeN) (e : p3emEdge) :
    C (cl22Resolve p X L) e =
      SComplex.sumRL L (fun c => TreeR.ofQ (pt e.2 c) * C X e) := by
  induction L with
  | nil => exact omegaHaarCompletion_pair_zero_left p _
  | cons c L ih =>
    change B (A (cl22Child p c (cl22Back p c X)) (cl22Resolve p X L)) (r163EdgeUnit p e) = _
    rw [omegaHaarCompletion_pair_add_left]
    change C (cl22Child p c (cl22Back p c X)) e + C (cl22Resolve p X L) e = _
    rw [cl22_child_back_coord,ih]
    by_cases he : e.2 = c
    · subst c
      simp only [ite_true,pt_self,TreeR.ofQ_one,one_mul,SComplex.sumRL]
    · simp only [ite_eq_right he,pt_ne (Ne.symm he),TreeR.ofQ_zero,zero_mul,SComplex.sumRL]

theorem cl22_resolve_coord (X : H) (L : List TreeN) (hL : NodupL L) (e : p3emEdge) :
    C (cl22Resolve p X L) e = if memB e.2 L then C X e else 𝟘 := by
  rw [cl22_resolve_coord_sum]
  cases h : memB e.2 L
  · have hn := (memB_false_iff _ _).1 h
    simp only [Bool.false_eq_true,ite_false]
    apply SComplex.sumRL_eq_zero
    intro c hc
    have he : e.2 ≠ c := fun he => hn (he.symm ▸ hc)
    rw [pt_ne (Ne.symm he),TreeR.ofQ_zero,zero_mul]
  · have hm := (memB_iff _ _).1 h
    rw [SComplex.sumRL_pt_mem hL hm,ite_eq_left (show true = true from rfl)]

theorem cl22_resolve_fixed_iff (X : H) (L : List TreeN) (hL : NodupL L) :
    cl22Resolve p X L = X ↔ ∀ e, ¬ InL e.2 L → C X e = 𝟘 := by
  constructor
  · intro h e he
    rw [← h,cl22_resolve_coord p X L hL,ite_eq_right (by rw [memB_false he]; decide)]
  · intro h
    apply r164EdgeCoord_ext
    intro e
    rw [cl22_resolve_coord p X L hL]
    cases he : memB e.2 L
    · simp only [Bool.false_eq_true,ite_false]
      exact (h e ((memB_false_iff _ _).1 he)).symm
    · simp only [ite_true]

theorem cl22_resolve_omitted_unit (L : List TreeN) (hL : NodupL L) (e : p3emEdge)
    (he : ¬ InL e.2 L) : cl22Resolve p (r163EdgeUnit p e) L ≠ r163EdgeUnit p e := by
  intro hx
  have hz := (cl22_resolve_fixed_iff p (r163EdgeUnit p e) L hL).1 hx e he
  change B (r163EdgeUnit p e) (r163EdgeUnit p e) = 𝟘 at hz
  rw [r163EdgeUnit_pair_self] at hz
  exact (TreeR.lt_irrefl 𝟘) (hz ▸ TreeR.zero_lt_one)

theorem cl22_resolve_idem (X : H) (L : List TreeN) (hL : NodupL L) :
    cl22Resolve p (cl22Resolve p X L) L = cl22Resolve p X L := by
  apply (cl22_resolve_fixed_iff p (cl22Resolve p X L) L hL).2
  intro e he
  rw [cl22_resolve_coord p X L hL,ite_eq_right (by rw [memB_false he]; decide)]

theorem cl22_resolve_selfAdjoint (X Y : H) (L : List TreeN) :
    B (cl22Resolve p X L) Y = B X (cl22Resolve p Y L) := by
  induction L with
  | nil => rw [cl22Resolve,cl22Resolve,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]
  | cons c L ih =>
    change B (A (cl22Child p c (cl22Back p c X)) (cl22Resolve p X L)) Y =
      B X (A (cl22Child p c (cl22Back p c Y)) (cl22Resolve p Y L))
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,ih,cl22_adjoint]
    rw [omegaHaarCompletion_pair_comm p X (cl22Child p c (cl22Back p c Y)),cl22_adjoint,
      omegaHaarCompletion_pair_comm p (cl22Back p c Y) (cl22Back p c X)]

private def cl22MaxLabel : List TreeN → TreeN
  | [] => TreeN.zero
  | c :: L => TreeN.maxN c (cl22MaxLabel L)

private theorem cl22_label_le_bound (L : List TreeN) (c : TreeN) (h : InL c L) :
    TreeN.PathLE c (cl22MaxLabel L) := by
  induction L with
  | nil => exact False.elim h
  | cons d L ih =>
    rcases h with he | ht
    · rw [he]
      exact TreeN.le_maxN_left _ _
    · exact TreeN.le_trans (ih ht) (TreeN.le_maxN_right _ _)

theorem cl22_finite_labels_strict (L : List TreeN) (hL : NodupL L) :
    ∃ X : H, cl22Resolve p X L ≠ X := by
  let c := TreeN.succ (cl22MaxLabel L)
  have hc : ¬ InL c L := by
    intro hm
    exact TreeN.lt_irrefl _ (TreeN.lt_of_le_of_lt (cl22_label_le_bound L c hm)
      (TreeN.lt_succ_self (cl22MaxLabel L)))
  exact ⟨r163EdgeUnit p (p,c), cl22_resolve_omitted_unit p L hL (p,c) hc⟩

def cl22Ancestor : TreeN → p3emEdge → p3emEdge
  | [], e => e
  | _ :: n, e => cl22Ancestor n (p3emParentEdge e)

def cl22AllowedHistory (L : List TreeN) (X : H) : Prop :=
  ∀ n e, ¬ InL (cl22Ancestor n e).2 L → C X e = 𝟘

theorem cl22_history_child {L : List TreeN} {c : TreeN} (hc : InL c L)
    {X : H} (hx : cl22AllowedHistory p L X) : cl22AllowedHistory p L (cl22Child p c X) := by
  intro n e he
  rw [cl22_child_coord]
  by_cases hm : e.2 = c
  · rw [ite_eq_left hm]
    cases n with
    | nil => exact (he (hm.symm ▸ hc)).elim
    | cons u n => exact hx n (p3emParentEdge e) he
  · rw [ite_eq_right hm]

theorem cl22_history_back {L : List TreeN} (c : TreeN)
    {X : H} (hx : cl22AllowedHistory p L X) : cl22AllowedHistory p L (cl22Back p c X) := by
  intro n e he
  rw [cl22_back_coord]
  apply hx (TreeN.succ n) (p3emChildEdge c e)
  change ¬ InL (cl22Ancestor n (p3emParentEdge (p3emChildEdge c e))).2 L
  rw [p3em_parent_child]
  exact he

theorem cl22_history_resolution {L : List TreeN} (hL : NodupL L)
    {X : H} (hx : cl22AllowedHistory p L X) : cl22Resolve p X L = X :=
  (cl22_resolve_fixed_iff p X L hL).2 (fun e he => hx TreeN.zero e he)

private theorem cl22_spine_history (n : TreeN) (z : TreeZ) :
    (cl22Ancestor n ((OmegaNode.spine z : OmegaNode TreeN.zero),TreeN.zero)).2 = TreeN.zero := by
  induction n generalizing z with
  | nil => rfl
  | cons u n ih => exact ih (z + -TreeZ.oneZ)

private theorem cl22_history_hits_zero (v : OmegaNode TreeN.zero) (c : TreeN) :
    ∃ n, (cl22Ancestor n (v,c)).2 = TreeN.zero := by
  cases v with
  | spine z => exact ⟨TreeN.succ TreeN.zero,rfl⟩
  | side z d hd w =>
    induction w generalizing c with
    | nil => exact ⟨TreeN.succ (TreeN.succ TreeN.zero),rfl⟩
    | cons t w ih =>
      obtain ⟨n,hn⟩ := ih t
      exact ⟨TreeN.succ n,hn⟩

theorem cl22_history_nonzero_iff (L : List TreeN) :
    (∃ X : H, cl22AllowedHistory p L X ∧ X ≠ Z) ↔ InL TreeN.zero L := by
  constructor
  · intro ⟨X,hX,hne⟩
    cases hh : memB TreeN.zero L
    · have hnot := (memB_false_iff _ _).1 hh
      apply False.elim
      apply hne
      apply r164EdgeCoord_ext
      intro e
      obtain ⟨n,hn⟩ := cl22_history_hits_zero e.1 e.2
      have hz := hX n e (fun he => hnot (hn ▸ he))
      change C X e = B Z (r163EdgeUnit p e)
      rw [hz,omegaHaarCompletion_pair_zero_left]
    · exact (memB_iff _ _).1 hh
  · intro h
    let e : p3emEdge := (.spine TreeZ.zeroZ,TreeN.zero)
    refine ⟨r163EdgeUnit p e,?_,?_⟩
    · intro n f hf
      by_cases he : f = e
      · subst f
        apply False.elim
        apply hf
        change InL (cl22Ancestor n ((OmegaNode.spine TreeZ.zeroZ : OmegaNode TreeN.zero),
          TreeN.zero)).2 L
        rw [cl22_spine_history]
        exact h
      · exact r163EdgeUnit_pair_distinct p e f he
    · intro he
      have hp := r163EdgeUnit_pair_self p e
      rw [he,omegaHaarCompletion_pair_zero_left] at hp
      exact TreeR.lt_irrefl 𝟘 (hp.symm ▸ TreeR.zero_lt_one)

private theorem cl22_energy_add_of_cross_zero (X Y : H) (h : B X Y = 𝟘) :
    E (A X Y) = E X + E Y := by
  rw [← omegaHaarCompletion_pair_self p (A X Y),
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p Y X,h,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,add_zero,zero_add]

theorem cl22_resolve_energy (X : H) (L : List TreeN) (hL : NodupL L) :
    E (cl22Resolve p X L) = SComplex.sumRL L (fun c => E (cl22Back p c X)) := by
  induction L with
  | nil =>
    change E Z = 𝟘
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left]
  | cons c L ih =>
    change E (A (cl22Child p c (cl22Back p c X)) (cl22Resolve p X L)) = _
    have hz : B (cl22Child p c (cl22Back p c X)) (cl22Resolve p X L) = 𝟘 := by
      apply cl22_disjoint_pair
      intro e
      by_cases he : e.2 = c
      · have ho : ¬ InL e.2 L := fun hf => hL.1 (he ▸ hf)
        rw [cl22_resolve_coord p X L hL.2,ite_eq_right (by rw [memB_false ho]; decide),mul_zero]
      · rw [cl22_child_coord,ite_eq_right he,zero_mul]
    rw [cl22_energy_add_of_cross_zero p _ _ hz,cl22_child_energy,ih hL.2]
    rfl

theorem cl22_resolve_energy_split (X : H) (L : List TreeN) (hL : NodupL L) :
    E X = SComplex.sumRL L (fun c => E (cl22Back p c X)) + E (D X (cl22Resolve p X L)) := by
  let R := cl22Resolve p X L
  have hc : B R (D X R) = 𝟘 := by
    apply cl22_disjoint_pair
    intro e
    change C (cl22Resolve p X L) e * (C (D X R) e) = _
    rw [cl22_resolve_coord p X L hL]
    cases he : memB e.2 L
    · simp only [Bool.false_eq_true,ite_false,zero_mul]
    · simp only [ite_true]
      change _ * B (D X R) (r163EdgeUnit p e) = _
      rw [omegaHaarCompletion_pair_difference_left]
      change _ * (C X e + -C (cl22Resolve p X L) e) = _
      rw [cl22_resolve_coord p X L hL,ite_eq_left he,add_neg_cancel,mul_zero]
  have hsum : A R (D X R) = X := by
    apply r164EdgeCoord_ext
    intro e
    change B (A R (D X R)) (r163EdgeUnit p e) = _
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,add_comm]
    exact LocalStar.sub_add_cancel' _ _
  calc
    E X = E (A R (D X R)) := congrArg E hsum.symm
    _ = E R + E (D X R) := cl22_energy_add_of_cross_zero p _ _ hc
    _ = _ := congrArg (fun r => r + E (D X R)) (cl22_resolve_energy p X L hL)

end
end LocalStar.Rootless
