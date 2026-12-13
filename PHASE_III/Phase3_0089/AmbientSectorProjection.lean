import Phase3_0089.NamedEdgeMask

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (root : OmegaNode TreeN.zero) (b : TreeN)
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "cut" => omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b))

def p3cmSectorFlag (e : OmegaOrientedEdge TreeN.zero) : Bool :=
  if e = e0 then true else memB e (cut (TreeN.succ (Word.depth (omegaModeRelativeWord root e.1))))

theorem p3cm_sector_flag_iff (e : OmegaOrientedEdge TreeN.zero) : p3cmSectorFlag root b e = true ↔ P3cgSectorEdge root b e := by
  unfold p3cmSectorFlag P3cgSectorEdge
  by_cases he : e = e0
  · rw [ite_eq_left he]
    exact ⟨fun _ => Or.inl he,fun _ => rfl⟩
  · rw [ite_eq_right he]
    constructor
    · intro h
      exact Or.inr ⟨_,(memB_iff _ _).mp h⟩
    · intro h
      cases h with
      | inl h => exact (he h).elim
      | inr h =>
        obtain ⟨n,hn⟩ := h
        exact (memB_iff _ _).mpr (p3cf_cut_canonical_bound root b e n hn)
end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "O" => omegaHaarCompletion_zero p
local notation "S" => omegaHaarCompletion_scale p
local notation "plus" => omegaHaarCompletion_add p
local notation "P" => omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root b)
local notation "V" => p3clSectorVariation p root b
local notation "B" => p3clRadialProjection p root b
local notation "L" => p3bzRadialLimit p root b
local notation "C" => S (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root))
local notation "R" => D C L
local notation "M" => p3cmEdgeMask p (p3cmSectorFlag root b)
local notation "cs" => omegaSelectedChildIndices (TreeN.succ b)
local notation "Q" => p3cjRealProject p root (TreeN.succ b)
local notation "normal" => p3ciSectorNormal p root (TreeN.succ b)
local notation "ball" => (fun n => FTree.verts (Tfull (TreeN.succ (TreeN.succ b)) n))

theorem p3cm_sector_mask_supported (X : H) : P3cgSupported p root b (M X) := by
  intro e he
  rw [p3cm_edge_mask_coord]
  cases hf : p3cmSectorFlag root b e with
  | false => rfl
  | true => exact (he ((p3cm_sector_flag_iff root b e).mp hf)).elim

theorem p3cm_sector_mask_fixed (X : H) (hs : P3cgSupported p root b X) : M X = X := by
  apply p3cm_edge_mask_fixed
  intro e hf
  apply hs e
  intro he
  have ht := (p3cm_sector_flag_iff root b e).mpr he
  rw [hf] at ht
  exact Bool.noConfusion ht

def p3cmAmbientVariation (X : H) : H := V (M X)
local notation "W" => p3cmAmbientVariation p root b

theorem p3cm_ambient_variation_closed (X : H) : P3ccSectorClosure p root cs (W X) :=
  p3cl_sector_variation_in_closure p root b (M X) (p3cm_sector_mask_supported p root b X)

theorem p3cm_ambient_variation_fixed (X : H) (hx : P3ccSectorClosure p root cs X) : W X = X := by
  have h := (p3cl_sector_closure_iff p root b X).mp hx
  unfold p3cmAmbientVariation
  rw [p3cm_sector_mask_fixed p root b X h.1]
  exact p3cm_variation_fixed p root b X h.2.1 h.2.2

theorem p3cm_ambient_variation_idem (X : H) : W (W X) = W X :=
  p3cm_ambient_variation_fixed p root b (W X) (p3cm_ambient_variation_closed p root b X)

theorem p3cm_ambient_variation_selfAdjoint : R165SelfAdjoint p W := by
  intro X Y
  have hx := p3cm_sector_mask_fixed p root b (W X) (p3cg_closed_supported p root b (W X) (p3cm_ambient_variation_closed p root b X))
  have hy := p3cm_sector_mask_fixed p root b (W Y) (p3cg_closed_supported p root b (W Y) (p3cm_ambient_variation_closed p root b Y))
  calc
    E (W X) Y = E (M (W X)) Y := congrArg (fun Z => E Z Y) hx.symm
    _ = E (W X) (M Y) := p3cm_edge_mask_selfAdjoint p (p3cmSectorFlag root b) (W X) Y
    _ = E (M X) (W Y) := p3cm_variation_selfAdjoint p root b (M X) (M Y)
    _ = E X (M (W Y)) := p3cm_edge_mask_selfAdjoint p (p3cmSectorFlag root b) X (W Y)
    _ = E X (W Y) := congrArg (fun Z => E X Z) hy

theorem p3cm_ambient_variation_contraction (X : H) : omegaHaarCompletion_energy p (W X) ≤ omegaHaarCompletion_energy p X :=
  p3b_projection_contraction p W (p3cm_ambient_variation_selfAdjoint p root b) (p3cm_ambient_variation_idem p root b) X

theorem p3cm_ambient_variation_add (X Y : H) : W (plus X Y) = plus (W X) (W Y) := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  have h := p3cm_ambient_variation_selfAdjoint p root b
  rw [← h Z (plus X Y),omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h Z X,h Z Y]

theorem p3cm_ambient_variation_scale (t : TreeR QStar) (X : H) : W (S t X) = S t (W X) := by
  apply omegaHaarCompletion_pair_ext p
  intro Z
  have h := p3cm_ambient_variation_selfAdjoint p root b
  rw [← h Z (S t X),omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,h Z X]

theorem p3cm_ambient_variation_unique (F : H → H) (hF : R165SelfAdjoint p F)
    (hr : ∀ X, P3ccSectorClosure p root cs (F X)) (hf : ∀ X, P3ccSectorClosure p root cs X → F X = X) (X : H) : F X = W X := by
  have h₁ := p3cm_ambient_variation_fixed p root b (F X) (hr X)
  apply omegaHaarCompletion_pair_ext p
  intro Y
  calc
    E Y (F X) = E Y (W (F X)) := congrArg (fun Z => E Y Z) h₁.symm
    _ = E (W Y) (F X) := (p3cm_ambient_variation_selfAdjoint p root b Y (F X)).symm
    _ = E (F (W Y)) X := (hF (W Y) X).symm
    _ = E (W Y) X := congrArg (fun Z => E Z X) (hf (W Y) (p3cm_ambient_variation_closed p root b Y))
    _ = E Y (W X) := p3cm_ambient_variation_selfAdjoint p root b Y X

theorem p3cm_ambient_variation_best (X Y : H) (hy : P3ccSectorClosure p root cs Y) :
    E (D X (W X)) (D X (W X)) ≤ E (D X Y) (D X Y) := by
  apply p3ce_best_minimum p X (W X) Y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_left,p3cm_ambient_variation_selfAdjoint p root b X (W X),
    p3cm_ambient_variation_idem,p3cm_ambient_variation_selfAdjoint p root b X Y,
    p3cm_ambient_variation_fixed p root b Y hy,add_neg_cancel,add_neg_cancel,neg_zero,add_zero]

theorem p3cm_normal_supported (w : Word (Child (TreeN.succ (TreeN.succ b)))) : P3cgSupported p root b (normal w) := by
  intro e he
  unfold p3ciSectorNormal
  exact p3bo_marked_normal_coord_out p _ cs (omegaSelectedChildIndices_nodup _) e
    (fun h => he (p3cg_normal_support root b _ (omegaRegularSectorNode_selected root (TreeN.succ b) w) e h))

theorem p3cm_galerkin_mask (n : TreeN) (X : H) : Q n (M X) = Q n X := by
  apply p3bu_normal_solution_unique p (ball n) normal _ _ X
  · intro w hw
    have he : E (normal w) (M X) = E (normal w) X := by
      rw [← p3cm_edge_mask_selfAdjoint p (p3cmSectorFlag root b) (normal w) X,
        p3cm_sector_mask_fixed p root b (normal w) (p3cm_normal_supported p root b w)]
    exact (p3cj_real_normal_equation p root (TreeN.succ b) n (M X) w hw).trans he
  · exact p3cj_real_normal_equation p root (TreeN.succ b) n X

theorem p3cm_ambient_galerkin_limit (X : H) : OmegaHaarCompletionConverges p (fun n => Q n X) (W X) := by
  rw [show (fun n => Q n X) = (fun n => Q n (M X)) from funext (fun n => (p3cm_galerkin_mask p root b n X).symm)]
  exact p3cm_galerkin_limit p root b (M X) (p3cm_sector_mask_supported p root b X)

theorem p3cm_ambient_galerkin_bound (n : TreeN) (X : H) :
    r73HaarSqDist p (W X) (Q n X) ≤
      (𝟙 + TreeR.ofQ (inv ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b))) + -𝟙)) *
        r73HaarSqDist p (W X) (r164EdgeProjection p (p3cgSectorCut root b (TreeN.succ n)) (W X)) := by
  rw [← p3cm_galerkin_mask p root b n X]
  exact p3cm_galerkin_limit_bound p root b n (M X)

theorem p3cm_ambient_named_modulus (X : H) (A : OmegaHaarNamedEnergyCauchy p)
    (hA : omegaHaarNamedEnergy_class p A = W X) (j n : TreeN)
    (hn : TreeN.PathLE (p3clNamedGalerkinModulus p root A j) n) :
    r73HaarSqDist p (W X) (Q n X) ≤ TreeR.ofQ (eps (K := QStar) j) := by
  have h := p3cm_ambient_variation_closed p root b X
  rw [← hA] at h
  have hh := (p3cl_sector_closure_iff p root b (omegaHaarNamedEnergy_class p A)).mp h
  have he : Q n (W X) = Q n X :=
    (p3cm_galerkin_variation p root b n (M X)).trans (p3cm_galerkin_mask p root b n X)
  rw [← he,← hA]
  exact p3cl_named_galerkin_error p root b A j n hh.1 hh.2.1 hh.2.2 hn

theorem p3cm_ambient_variation_cone : W C = L := by
  have h : C = plus (plus L (S 𝟙 R)) O := by
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro Z
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
      add_comm (E Z L) (E Z C + -E Z L),LocalStar.sub_add_cancel']
  unfold p3cmAmbientVariation
  rw [p3cm_sector_mask_fixed p root b C (p3cg_cone_supported p root b)]
  exact (p3cm_sector_decomposition_unique p root b C L O 𝟙 (p3cc_radial_in_sector p root b)
    (omegaHaarCompletion_reminimize_zero p _) h).1

theorem p3cm_ambient_adjacent_noncommuting : W (p3cmAmbientVariation p root (TreeN.succ b) C) ≠ p3cmAmbientVariation p root (TreeN.succ b) (W C) :=
  p3cc_radial_sector_noncommuting p root b W (p3cmAmbientVariation p root (TreeN.succ b))
    (p3cm_ambient_variation_cone p root b) (p3cm_ambient_variation_cone p root (TreeN.succ b))
    (p3cm_ambient_variation_closed p root b) (p3cm_ambient_variation_closed p root (TreeN.succ b))
    (p3cm_ambient_variation_selfAdjoint p root (TreeN.succ b))
end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cmSectorFlag
#print axioms LocalStar.Rootless.p3cm_sector_flag_iff
#print axioms LocalStar.Rootless.p3cm_sector_mask_supported
#print axioms LocalStar.Rootless.p3cm_sector_mask_fixed
#print axioms LocalStar.Rootless.p3cmAmbientVariation
#print axioms LocalStar.Rootless.p3cm_ambient_variation_closed
#print axioms LocalStar.Rootless.p3cm_ambient_variation_fixed
#print axioms LocalStar.Rootless.p3cm_ambient_variation_idem
#print axioms LocalStar.Rootless.p3cm_ambient_variation_selfAdjoint
#print axioms LocalStar.Rootless.p3cm_ambient_variation_contraction
#print axioms LocalStar.Rootless.p3cm_ambient_variation_add
#print axioms LocalStar.Rootless.p3cm_ambient_variation_scale
#print axioms LocalStar.Rootless.p3cm_ambient_variation_unique
#print axioms LocalStar.Rootless.p3cm_ambient_variation_best
#print axioms LocalStar.Rootless.p3cm_normal_supported
#print axioms LocalStar.Rootless.p3cm_galerkin_mask
#print axioms LocalStar.Rootless.p3cm_ambient_galerkin_limit
#print axioms LocalStar.Rootless.p3cm_ambient_galerkin_bound
#print axioms LocalStar.Rootless.p3cm_ambient_named_modulus
#print axioms LocalStar.Rootless.p3cm_ambient_variation_cone
#print axioms LocalStar.Rootless.p3cm_ambient_adjacent_noncommuting
