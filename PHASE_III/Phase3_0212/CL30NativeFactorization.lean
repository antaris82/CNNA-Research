import Phase3_0212.CompletedBranchingRelations
import Rootless_Global.G554HaarCompletionScalarPairing
-- CL-30 (claim 45b0e1ad967b41149c649f31aef3f1dc): accepted candidate file candidates/CL-30/45b0e1ad967b41149c649f31aef3f1dc/NativeFactorization.lean, body verbatim; integrated as native module Phase3_0212.CL30NativeFactorization.

open LocalStar LocalStar.Rootless CSR CRing TField TOField TreeR ListOps

namespace LocalStar.Rootless.CL30

variable (p : OmegaNode TreeN.zero)

local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => cl22Child p
local notation "Z" => omegaHaarCompletion_zero p
local notation "L" => omegaSelectedChildIndices
local notation "η" => r163EdgeUnit p

def word (c d : TreeN) (X : H) := S c (S d X)

theorem word_energy (c d : TreeN) (X : H) : E (word p c d X) = E X := by
    exact (cl22_child_energy p c (S d X)).trans (cl22_child_energy p d X)

theorem word_pair_orthogonal (c d i j : TreeN) (h : c ≠ i ∨ d ≠ j) (X Y : H) :
        B (word p c d X) (word p i j Y) = 𝟘 := by
    by_cases hci : c = i
    · subst i
      have hdj : d ≠ j := h.elim (fun h => False.elim (h rfl)) id
      change B (S c (S d X)) (S c (S j Y)) = 𝟘
      rw [cl22_child_pair]
      exact cl22_cross p d j (Ne.symm hdj) X Y
    · exact cl22_cross p c i (Ne.symm hci) _ _

theorem word_labels_unique (c d i j : TreeN) (X : H) (hX : E X ≠ 𝟘)
        (he : word p c d X = word p i j X) : c = i ∧ d = j := by
    have hu : ∀ h : c ≠ i ∨ d ≠ j, False := by
        intro h
        have hOrth := word_pair_orthogonal p c d i j h X X
        rw [← he, omegaHaarCompletion_pair_self, word_energy] at hOrth
        exact hX hOrth
    refine ⟨?_, ?_⟩
    · by_cases hc : c = i
      · exact hc
      · exact False.elim (hu (Or.inl hc))
    · by_cases hd : d = j
      · exact hd
      · exact False.elim (hu (Or.inr hd))

def CanExchange (F G : List TreeN) (X : H) : Prop :=
    ∀ c, InL c F → ∀ d, InL d G →
        ∃ i j, InL i G ∧ InL j F ∧ word p c d X = word p i j X

theorem exchange_iff_same_labels (F G : List TreeN) (X : H) (hX : E X ≠ 𝟘)
        (hF : ∃ c, InL c F) (hG : ∃ d, InL d G) :
        CanExchange p F G X ↔ ∀ c, InL c F ↔ InL c G := by
    constructor
    · intro h c
      constructor
      · intro hc
        obtain ⟨d,hd⟩ := hG
        obtain ⟨i,j,hi,_,he⟩ := h c hc d hd
        obtain ⟨rfl,_⟩ := word_labels_unique p c d i j X hX he
        exact hi
      · intro hc
        obtain ⟨d,hd⟩ := hF
        obtain ⟨i,j,_,hj,he⟩ := h d hd c hc
        obtain ⟨_,rfl⟩ := word_labels_unique p d c i j X hX he
        exact hj
    · intro h c hc d hd
      exact ⟨c,d,(h c).mp hc,(h d).mpr hd,rfl⟩

theorem selected_zero_mem (b : TreeN) : InL TreeN.zero (L b) :=
    (omegaSelectedChildIndices_mem_iff _ _).mpr (TreeN.zero_lt_succ b)

theorem selected_extra_mem (b d : TreeN) (h : TreeN.PathLT b d) :
        InL (TreeN.succ b) (L d) ∧ ¬ InL (TreeN.succ b) (L b) := by
    constructor
    · apply (omegaSelectedChildIndices_mem_iff _ _).mpr
      exact TreeN.PathLT.succ_lt _ _ h
    · intro hm
      exact TreeN.lt_irrefl _ ((omegaSelectedChildIndices_mem_iff _ _).mp hm)

theorem selected_no_exchange (b d : TreeN) (h : TreeN.PathLT b d) (X : H) (hX : E X ≠ 𝟘) :
        ¬ CanExchange p (L d) (L b) X := by
    intro he
    have hh := (exchange_iff_same_labels p _ _ X hX
        ⟨TreeN.zero, selected_zero_mem d⟩ ⟨TreeN.zero, selected_zero_mem b⟩).mp he
    have hx := selected_extra_mem b d h
    exact hx.2 ((hh (TreeN.succ b)).mp hx.1)

theorem energy_of_edge_unit (e : p3emEdge) : E (η e) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self, r163EdgeUnit_pair_self]

theorem smaller_resolution_misses_unit (b d : TreeN) (h : TreeN.PathLT b d) :
        ∃ X : H, cl22AllowedHistory p (L d) X ∧ E X = 𝟙 ∧
          cl22Resolve p X (L b) = Z := by
    let x := η (cl24SpineEdge TreeZ.zeroZ)
    let c := TreeN.succ b
    have hc := selected_extra_mem b d h
    have ha := cl24_spine_unit_selected p (L d) (selected_zero_mem d) TreeZ.zeroZ
    have hs := cl22_history_child p hc.1 ha
    have hmiss := cl24_omitted_range p (L b) (omegaSelectedChildIndices_nodup b) c hc.2 x
    exact ⟨S c x, hs, hmiss.2.trans (energy_of_edge_unit p _), hmiss.1⟩

abbrev Term := TreeN × TreeN × TreeR QStar

def readCombination (X : H) : List Term → H
    | [] => Z
    | t :: ts => omegaHaarCompletion_add p
        (omegaHaarCompletion_scale p t.2.2 (word p t.1 t.2.1 X)) (readCombination X ts)

theorem excluded_outer_pair (c d : TreeN) (X : H) (ts : List Term)
        (hs : ∀ t, InL t ts → t.1 ≠ c) :
        B (word p c d X) (readCombination p X ts) = 𝟘 := by
    induction ts with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons t ts ih =>
      have h := word_pair_orthogonal p c d t.1 t.2.1 (Or.inl (Ne.symm (hs t (Or.inl rfl)))) X X
      have ht := ih (fun u hu => hs u (Or.inr hu))
      rw [readCombination, omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
          h, ht, mul_zero, add_zero]

theorem excluded_outer_energy_gap (c d : TreeN) (X : H) (ts : List Term)
        (hs : ∀ t, InL t ts → t.1 ≠ c) :
        E (D (word p c d X) (readCombination p X ts)) = E X + E (readCombination p X ts) := by
    have h := excluded_outer_pair p c d X ts hs
    have h' : B (readCombination p X ts) (word p c d X) = 𝟘 :=
        (omegaHaarCompletion_pair_comm p _ _).trans h
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        h, h', neg_zero, add_zero, zero_add, neg_neg, omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self, word_energy]

theorem selected_reverse_unit_gap (b d : TreeN) (h : TreeN.PathLT b d) (e : p3emEdge)
        (ts : List Term) (hB : ∀ t, InL t ts → InL t.1 (L b)) :
        𝟙 ≤ E (D (word p (TreeN.succ b) TreeN.zero (η e)) (readCombination p (η e) ts)) := by
    have hy := (selected_extra_mem b d h).2
    have hx : ∀ t, InL t ts → t.1 ≠ TreeN.succ b := by
        intro t ht hv
        exact hy (hv ▸ hB t ht)
    rw [excluded_outer_energy_gap p _ _ _ _ hx, energy_of_edge_unit]
    have hn := omegaHaarCompletion_energy_nonneg p (readCombination p (η e) ts)
    have hsum := TreeR.add_le_add (TreeR.le_refl (𝟙 : TreeR QStar)) hn
    rw [add_zero] at hsum
    exact hsum

theorem outer_resolution_orthogonal (F : List TreeN) (hF : NodupL F)
        (c : TreeN) (hc : ¬ InL c F) (X Y : H) (hY : cl22Resolve p Y F = Y) :
        B (S c X) Y = 𝟘 := by
    have hback : cl22Back p c Y = Z := by
        apply r164EdgeCoord_ext
        intro e
        rw [cl22_back_coord]
        have hsupport := (cl22_resolve_fixed_iff p Y F hF).mp hY
        rw [hsupport (p3emChildEdge c e) hc]
        exact (omegaHaarCompletion_pair_zero_left p _).symm
    rw [cl22_adjoint, hback, omegaHaarCompletion_pair_zero_right]

theorem outer_resolution_energy_gap (F : List TreeN) (hF : NodupL F)
        (c : TreeN) (hc : ¬ InL c F) (X Y : H) (hY : cl22Resolve p Y F = Y) :
        E (D (S c X) Y) = E X + E Y := by
    have h := outer_resolution_orthogonal p F hF c hc X Y hY
    have h' : B Y (S c X) = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans h
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
        h, h', neg_zero, add_zero, zero_add, neg_neg, omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_self, cl22_child_energy]

theorem selected_outer_unit_sharp (b d : TreeN) (h : TreeN.PathLT b d) (e : p3emEdge) :
        ∃ c, InL c (L d) ∧ ¬ InL c (L b) ∧
        (∀ Y : H, cl22Resolve p Y (L b) = Y →
            𝟙 ≤ E (D (word p c TreeN.zero (η e)) Y)) ∧
          E (D (word p c TreeN.zero (η e)) Z) = 𝟙 := by
    let c := TreeN.succ b
    have hmem := selected_extra_mem b d h
    have hn := omegaSelectedChildIndices_nodup b
    have hzero : cl22Resolve p Z (L b) = Z :=
        (cl22_resolve_fixed_iff p Z _ hn).mpr (fun e _ => omegaHaarCompletion_pair_zero_left p _)
    refine ⟨c, hmem.1, hmem.2, ?_, ?_⟩
    · intro Y hY
      rw [word, outer_resolution_energy_gap p _ hn c hmem.2 _ _ hY, cl22_child_energy, energy_of_edge_unit]
      have h := TreeR.add_le_add (TreeR.le_refl (𝟙 : TreeR QStar))
          (omegaHaarCompletion_energy_nonneg p Y)
      rw [add_zero] at h
      exact h
    · rw [word, outer_resolution_energy_gap p _ hn c hmem.2 _ _ hzero, cl22_child_energy, energy_of_edge_unit,
          ← omegaHaarCompletion_pair_self p Z, omegaHaarCompletion_pair_zero_left, add_zero]


theorem child_sign_distinct (c : TreeN) (e : p3emEdge) :
        (fun X => omegaHaarCompletion_scale p (-𝟙) (S c X)) ≠ S c := by
    intro he
    have hu := congrFun he (η e)
    have h := congrArg (fun Y => B Y (S c (η e))) hu
    change B (omegaHaarCompletion_scale p (-𝟙) (S c (η e))) (S c (η e)) =
        B (S c (η e)) (S c (η e)) at h
    rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_self,
        cl22_child_energy, energy_of_edge_unit, mul_one] at h
    have hz : (𝟘 : TreeR QStar) < 𝟙 := TreeR.zero_lt_one
    have hn := TreeR.add_lt_add_right (-𝟙) hz
    rw [zero_add, add_neg_cancel, h] at hn
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hz hn)

theorem no_independent_colour_sign (b d : TreeN) (e : p3emEdge)
        (τ : (H → H) → (H → H))
        (hb : ∀ c, InL c (L b) → τ (S c) = fun X => omegaHaarCompletion_scale p (-𝟙) (S c X))
        (hd : ∀ c, InL c (L d) → τ (S c) = S c) : False :=
    child_sign_distinct p TreeN.zero e
      ((hb _ (selected_zero_mem b)).symm.trans (hd _ (selected_zero_mem d)))


end LocalStar.Rootless.CL30

#print axioms LocalStar.Rootless.CL30.word_labels_unique
#print axioms LocalStar.Rootless.CL30.exchange_iff_same_labels
#print axioms LocalStar.Rootless.CL30.selected_no_exchange
#print axioms LocalStar.Rootless.CL30.smaller_resolution_misses_unit
#print axioms LocalStar.Rootless.CL30.excluded_outer_energy_gap
#print axioms LocalStar.Rootless.CL30.selected_reverse_unit_gap

#print axioms LocalStar.Rootless.CL30.outer_resolution_energy_gap
#print axioms LocalStar.Rootless.CL30.selected_outer_unit_sharp

#print axioms LocalStar.Rootless.CL30.no_independent_colour_sign
