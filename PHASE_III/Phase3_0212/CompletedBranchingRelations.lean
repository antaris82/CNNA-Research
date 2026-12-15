import Phase3_0137.CompletedBranching
import Phase3_0119.SelectionTransport
import Phase3_0135.BranchingBalance
import Phase3_0135.BranchingDegree
import Rootless_Global.G520HaarNestedSectorTransfer
-- CL-24 (claim a29e0c0e60ee433d8f2019ef0427f7a0): accepted candidate CompletedBranchingRelations.lean, body verbatim.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "C" => r164EdgeCoord p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "S" => cl22Child p
local notation "S†" => cl22Back p
local notation "T" => fun t => p3selTransport t p
local notation "τ" => r237TranslateEdge
local notation "η" => r163EdgeUnit p

theorem cl24_full_toeplitz (L : List TreeN) (hL : NodupL L) :
    (∀ c X, S† c (S c X) = X) ∧
    (∀ c d : TreeN, d ≠ c → ∀ X, S† c (S d X) = Z) ∧
    (∀ X, cl22Resolve p (cl22Resolve p X L) L = cl22Resolve p X L) ∧
    (∀ X Y, B (cl22Resolve p X L) Y = B X (cl22Resolve p Y L)) ∧
    (∃ X, cl22Resolve p X L ≠ X) :=
    ⟨cl22_back_child p, cl22_back_child_other p,
      fun X => cl22_resolve_idem p X L hL,
      fun X Y => cl22_resolve_selfAdjoint p X Y L,
      cl22_finite_labels_strict p L hL⟩

theorem cl24_omitted_range (L : List TreeN) (hL : NodupL L) (c : TreeN)
    (hc : ¬ InL c L) (X : H) :
    cl22Resolve p (S c X) L = Z ∧ E (S c X) = E X := by
    refine ⟨?_, cl22_child_energy p c X⟩
    apply r164EdgeCoord_ext
    intro e
    rw [cl22_resolve_coord p _ L hL]
    by_cases he : e.2 = c
    · have hnot : ¬ InL e.2 L := fun hi => hc (he ▸ hi)
      rw [memB_false hnot]
      exact (omegaHaarCompletion_pair_zero_left p _).symm
    · rw [cl22_child_coord, ite_eq_right he]
      split <;> exact (omegaHaarCompletion_pair_zero_left p _).symm

theorem cl24_selected_cuntz (b : TreeN) (X : H)
    (hx : cl22AllowedHistory p (omegaSelectedChildIndices b) X) :
    cl22Resolve p X (omegaSelectedChildIndices b) = X ∧
    E X = SComplex.sumRL (omegaSelectedChildIndices b) (fun c => E (S† c X)) ∧
    (∀ c, InL c (omegaSelectedChildIndices b) →
      cl22AllowedHistory p (omegaSelectedChildIndices b) (S c X)) ∧
    (∀ c, cl22AllowedHistory p (omegaSelectedChildIndices b) (S† c X)) := by
    have hL := omegaSelectedChildIndices_nodup b
    have hr := cl22_history_resolution p hL hx
    refine ⟨hr, ?_, fun c hc => cl22_history_child p hc hx,
      fun c => cl22_history_back p c hx⟩
    exact (congrArg E hr).symm.trans (cl22_resolve_energy p X _ hL)

abbrev CL24Selected (b : TreeN) := {X : H // cl22AllowedHistory p (omegaSelectedChildIndices b) X}

def cl24SelectedChild (b : TreeN) (c : TreeN) (hc : InL c (omegaSelectedChildIndices b))
    (X : CL24Selected p b) : CL24Selected p b :=
    ⟨S c X.1, cl22_history_child p hc X.2⟩

def cl24SelectedBack (b : TreeN) (c : TreeN) (X : CL24Selected p b) : CL24Selected p b :=
    ⟨S† c X.1, cl22_history_back p c X.2⟩

theorem cl24_selected_back_child (b : TreeN) (c : TreeN)
    (hc : InL c (omegaSelectedChildIndices b)) (X : CL24Selected p b) :
    cl24SelectedBack p b c (cl24SelectedChild p b c hc X) = X :=
    Subtype.ext (cl22_back_child p c X.1)

theorem cl24_selected_pair_adjoint (b : TreeN) (c : TreeN)
    (hc : InL c (omegaSelectedChildIndices b)) (X Y : CL24Selected p b) :
    B (cl24SelectedChild p b c hc X).1 Y.1 =
      B X.1 (cl24SelectedBack p b c Y).1 :=
    cl22_adjoint p c X.1 Y.1

theorem cl24_transport_coord (t : TreeZ) (X : H) (e : p3emEdge) :
    C (T t X) e = C X (τ t e) := by
    rw [r164EdgeCoord_drop, r164EdgeCoord_drop]
    unfold omegaRealEdgeDrop
    rw [p3sel_transport_at, p3sel_transport_at]
    change _ = _ + -(omegaHaarNamedEnergyCompletion_pinned p X).potential
      (omegaStep TreeN.zero (omegaTranslate TreeN.zero t e.1) e.2)
    rw [← omegaTranslate_step]
    exact add_sub_add_right _ _ _

private theorem cl24_translate_child_edge (t : TreeZ) (c : TreeN) (e : p3emEdge) :
    τ t (p3emChildEdge c e) = p3emChildEdge c (τ t e) :=
    p3emHost_translate_child t c e

private theorem cl24_translate_parent_edge (t : TreeZ) (e : p3emEdge) :
    τ t (p3emParentEdge e) = p3emParentEdge (τ t e) := by
    have h := cl24_translate_child_edge t e.2 (p3emParentEdge e)
    rw [p3em_child_parent] at h
    have hp := congrArg p3emParentEdge h
    rw [p3em_parent_child] at hp
    exact hp.symm

theorem cl24_transport_back (t : TreeZ) (c : TreeN) (X : H) :
    T t (S† c X) = S† c (T t X) := by
    apply r164EdgeCoord_ext
    intro e
    rw [cl24_transport_coord, cl22_back_coord,
      cl22_back_coord, cl24_transport_coord, cl24_translate_child_edge]

theorem cl24_transport_child (t : TreeZ) (c : TreeN) (X : H) :
    T t (S c X) = S c (T t X) := by
    apply r164EdgeCoord_ext
    intro e
    rw [cl24_transport_coord, cl22_child_coord, cl22_child_coord, cl24_transport_coord,
      cl24_translate_parent_edge]
    rfl

private theorem cl24_translate_ancestor (t : TreeZ) (n : TreeN) (e : p3emEdge) :
    cl22Ancestor n (τ t e) = τ t (cl22Ancestor n e) := by
    induction n generalizing e with
    | nil => rfl
    | cons h n ih =>
        change cl22Ancestor n (p3emParentEdge (τ t e)) =
          τ t (cl22Ancestor n (p3emParentEdge e))
        rw [← cl24_translate_parent_edge, ih]

theorem cl24_transport_history (L : List TreeN) (t : TreeZ) (X : H)
    (hx : cl22AllowedHistory p L X) : cl22AllowedHistory p L (T t X) := by
    intro n e he
    rw [cl24_transport_coord]
    apply hx n (τ t e)
    rw [cl24_translate_ancestor]
    exact he

theorem cl24_transport_resolve (L : List TreeN) (hL : NodupL L) (t : TreeZ) (X : H) :
    T t (cl22Resolve p X L) = cl22Resolve p (T t X) L := by
    apply r164EdgeCoord_ext
    intro e
    rw [cl24_transport_coord, cl22_resolve_coord p _ _ hL,
      cl22_resolve_coord p _ _ hL, cl24_transport_coord]
    rfl

theorem cl24_transport_adjoint (t : TreeZ) (X Y : H) :
    B (T t X) Y = B X (T (-t) Y) := by
    have h := p3sel_transport_pair t p X (T (-t) Y)
    rw [p3sel_transport_right_inverse] at h
    exact h

def cl24SpineEdge (z : TreeZ) : p3emEdge :=
    (.spine z, TreeN.zero)

private theorem cl24_spine_history (z : TreeZ) (n : TreeN) :
    (cl22Ancestor n (cl24SpineEdge z)).2 = TreeN.zero := by
    induction n generalizing z with
    | nil => rfl
    | cons h n ih => exact ih (z + -TreeZ.oneZ)

theorem cl24_spine_unit_selected (L : List TreeN) (hL : InL TreeN.zero L) (z : TreeZ) :
    cl22AllowedHistory p L (η (cl24SpineEdge z)) := by
    intro n e he
    by_cases h : cl24SpineEdge z = e
    · subst e
      exact False.elim (he (by rw [cl24_spine_history]; exact hL))
    · exact r163EdgeUnit_pair_distinct p _ _ (Ne.symm h)

theorem cl24_transport_moves_selected (b : TreeN) (t : TreeZ) (ht : t ≠ TreeZ.zeroZ) :
    ∃ X : H, cl22AllowedHistory p (omegaSelectedChildIndices b) X ∧
      ∀ a : TreeR QStar, T t X ≠ omegaHaarCompletion_scale p a X := by
    let e := cl24SpineEdge TreeZ.zeroZ
    have hzero := (omegaSelectedChildIndices_mem_iff b TreeN.zero).2
      (TreeN.lt_of_le_of_lt (TreeN.zero_le b) (TreeN.lt_succ_self b))
    refine ⟨η e, cl24_spine_unit_selected p _ hzero _, ?_⟩
    intro a ha
    have he : τ t (cl24SpineEdge (-t)) = e := by
      change cl24SpineEdge (-t + t) = e
      rw [TreeZ.neg_add_cancel']
    have hne : e ≠ cl24SpineEdge (-t) := by
      intro hh
      have hh' : TreeZ.zeroZ = -t := OmegaNode.spine.inj (congrArg Prod.fst hh)
      have hh'' := congrArg (fun z : TreeZ => -z) hh'
      change -(𝟘 : TreeZ) = - -t at hh''
      rw [neg_zero, neg_neg] at hh''
      exact ht hh''.symm
    have hc := congrArg (fun X => C X (cl24SpineEdge (-t))) ha
    rw [cl24_transport_coord, he] at hc
    change B (η e) (η e) = B (omegaHaarCompletion_scale p a (η e)) _ at hc
    rw [r163EdgeUnit_pair_self, omegaHaarCompletion_pair_scale_left,
      r163EdgeUnit_pair_distinct p _ _ (Ne.symm hne), mul_zero] at hc
    exact TreeR.lt_irrefl 𝟘 (hc ▸ TreeR.zero_lt_one)

def CL24AtHeight (z : TreeZ) (X : H) : Prop :=
    ∀ e : p3emEdge, omegaHeight TreeN.zero e.1 ≠ z → C X e = 𝟘

theorem cl24_child_degree (c : TreeN) (z : TreeZ) (X : H) (hx : CL24AtHeight p z X) :
    CL24AtHeight p (z + TreeZ.oneZ) (S c X) := by
    intro e he
    rw [cl22_child_coord]
    by_cases h : e.2 = c
    · rw [ite_eq_left h]
      apply hx
      intro hh
      have hh' := p3emHost_child_degree (p3emParentEdge e)
      change omegaHeight TreeN.zero (p3emChildEdge e.2 (p3emParentEdge e)).1 = _ at hh'
      rw [p3em_child_parent, hh] at hh'
      exact he hh'
    · rw [ite_eq_right h]

theorem cl24_forward_degree (t z : TreeZ) (X : H) (hx : CL24AtHeight p z X) :
    CL24AtHeight p (z + t) (T (-t) X) := by
    intro e he
    rw [cl24_transport_coord]
    apply hx
    intro hh
    change omegaHeight TreeN.zero (omegaTranslate TreeN.zero (-t) e.1) = z at hh
    rw [p3emHost_height_translate] at hh
    have hk := congrArg (fun v : TreeZ => v + t) hh
    change (omegaHeight TreeN.zero e.1 + -t) + t = z + t at hk
    rw [TreeZ.add_assoc', TreeZ.neg_add_cancel'] at hk
    change omegaHeight TreeN.zero e.1 + (𝟘 : TreeZ) = z + t at hk
    rw [add_zero] at hk
    exact he hk

def cl24BackSum (X : H) : List TreeN → H
  | [] => Z
  | c :: L => omegaHaarCompletion_add p (S† c X) (cl24BackSum X L)

theorem cl24_back_sum_coord (X : H) (L : List TreeN) (e : p3emEdge) :
    C (cl24BackSum p X L) e = SComplex.sumRL L (fun c => C X (p3emChildEdge c e)) := by
    induction L with
    | nil => exact omegaHaarCompletion_pair_zero_left p _
    | cons c L ih =>
        change B (omegaHaarCompletion_add p (S† c X) (cl24BackSum p X L)) (η e) = _
        rw [omegaHaarCompletion_pair_add_left]
        change C (S† c X) e + C (cl24BackSum p X L) e = _
        rw [cl22_back_coord, ih]
        rfl

theorem cl24_kirchhoff_iff (L : List TreeN) (X : H) :
    cl24BackSum p X L = X ↔
      ∀ e, C X e = SComplex.sumRL L (fun c => C X (p3emChildEdge c e)) := by
    constructor
    · intro h e
      exact (congrArg (fun Y => C Y e) h).symm.trans (cl24_back_sum_coord p X L e)
    · intro h
      apply r164EdgeCoord_ext
      intro e
      rw [cl24_back_sum_coord, ← h e]

theorem cl24_transport_back_sum (L : List TreeN) (t : TreeZ) (X : H) :
    T t (cl24BackSum p X L) = cl24BackSum p (T t X) L := by
    apply r164EdgeCoord_ext
    intro e
    rw [cl24_transport_coord, cl24_back_sum_coord, cl24_back_sum_coord]
    apply SComplex.sumRL_congr
    intro c _
    rw [cl24_transport_coord, cl24_translate_child_edge]

theorem cl24_projected_kirchhoff (a : OmegaHaarAnchorIndex) (X : H) :
    cl24BackSum p (omegaHaarCompletion_reminimize p a X)
      (omegaSelectedChildIndices (TreeN.succ a.b)) =
      omegaHaarCompletion_reminimize p a X :=
    (cl24_kirchhoff_iff p _ _).2 (p3en_projected_branch_balance p a X)

end
end LocalStar.Rootless
