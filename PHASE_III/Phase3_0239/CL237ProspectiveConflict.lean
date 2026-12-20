import Phase3_0239.CL237EqualConflict
import Phase3_0239.CL237ConflictDynamics

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ProspectiveConflict
open JoinedStar JoinedMean SharedTicks StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "I" => Child (r248Arity o)
local notation "F" => TreeR QStar

variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "E" => omegaHaarCompletion_energy p
local notation "M" => keep p i
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i

theorem same_present_opposite_strict :
    ∃ x z : H, M x = Z ∧ M z = Z ∧ E x = E z ∧ J x = J z ∧
      J (U x) < J (V x) ∧ J (V z) < J (U z) :=
  EqualConflict.opposite p i

theorem no_present_rule :
    ¬ ∃ choose : H → F → F → Bool, ∀ x : H,
      (J (U x) < J (V x) → choose (M x) (E x) (J x) = true) ∧
      (J (V x) < J (U x) → choose (M x) (E x) (J x) = false) :=
  EqualConflict.no_selector p i

theorem positive_tie :
    ∃ x : H, M x = Z ∧ 𝟘 < J x ∧ J (U x) = J x ∧ J (V x) = J x := by
  obtain ⟨h,hu,hv⟩ := StrictChoice.tie p i
  refine ⟨y p i,JoinedMean.erased p i,?_,hu.trans h.symm,hv.trans h.symm⟩
  change 𝟘 < E (ContrastMemory.C p i (y p i))
  rw [h]
  exact TreeR.zero_lt_one (K := QStar)

theorem maximal_for_every_word_iff (x : H) :
    (∀ w, J (run x w) = E x) ↔
      J x = E x ∧ J (U x) = E x ∧ J (V x) = E x := by
  constructor
  · intro h
    exact ⟨h [],h [false],h [true]⟩
  · rintro ⟨h,hu,hv⟩
    exact (ConflictDynamics.no_release p i x ((ConflictDynamics.maximal p i x).mp h)).mp ⟨hu,hv⟩

theorem fixed_positive_for_all_words (w : List Bool) :
    J (run (y p i) w) = 𝟙 :=
  ConflictDynamics.blocked p i w

theorem monotone_iff_word_invariant (g : H → F) :
    ((∀ x, g (U x) ≤ g x) ∧ (∀ x, g (V x) ≤ g x)) ↔
    ∀ x w, g (run x w) = g x := by
  constructor
  · rintro ⟨hu,hv⟩
    exact ConflictDynamics.no_common_descent p i g hu hv
  · intro h
    constructor
    · intro x
      rw [show U x = run x [false] from rfl, h x [false]]
      exact TreeR.le_refl _
    · intro x
      rw [show V x = run x [true] from rfl, h x [true]]
      exact TreeR.le_refl _

theorem hidden_unit_never_clears :
    ∃ x : H, ∀ w, ¬ J (run x w) = 𝟘 := by
  refine ⟨y p i,?_⟩
  intro w h
  have he := (fixed_positive_for_all_words p i w).symm.trans h
  have hp := TreeR.zero_lt_one (K := QStar)
  rw [he] at hp
  exact TreeR.lt_irrefl _ hp

theorem no_adaptive_finite_clearance : ¬ ∀ x : H, ∃ w, J (run x w) = 𝟘 := by
  intro h
  obtain ⟨x,hx⟩ := hidden_unit_never_clears p i
  obtain ⟨w,hw⟩ := h x
  exact hx w hw

theorem parent_strict_drop (x : H) (h : M x = Z) (hp : 𝟘 < E (M (U x))) :
    J (U x) < J x := by
  have he := ContrastMemory.split_energy p i (U x)
  rw [← omegaHaarCompletion_pair_self p (U x),StrictChoice.upper_pair,
    omegaHaarCompletion_pair_self] at he
  have hs := TreeR.add_lt_add_right (J (U x)) hp
  change 𝟘 + E (ContrastMemory.C p i (U x)) <
    E (M (U x)) + E (ContrastMemory.C p i (U x)) at hs
  rw [zero_add,he,← (ConflictDynamics.maximal p i x).mpr h] at hs
  exact hs

theorem child_strict_drop (x : H) (h : M x = Z) (hp : 𝟘 < E (M (V x))) :
    J (V x) < J x := by
  have he := ContrastMemory.split_energy p i (V x)
  rw [← omegaHaarCompletion_pair_self p (V x),StrictChoice.lower_pair,
    omegaHaarCompletion_pair_self] at he
  have hs := TreeR.add_lt_add_right (J (V x)) hp
  change 𝟘 + E (ContrastMemory.C p i (V x)) <
    E (M (V x)) + E (ContrastMemory.C p i (V x)) at hs
  rw [zero_add,he,← (ConflictDynamics.maximal p i x).mpr h] at hs
  exact hs

theorem each_turn_falls_on_some_input :
    (∃ x : H, J (U x) < J x) ∧ (∃ x : H, J (V x) < J x) :=
  ⟨⟨Interleave.lost p i,parent_strict_drop p i _ (Interleave.erased p i)
      (StrictChoice.upper_pos p i)⟩,
    ⟨ReverseRead.lost p i,child_strict_drop p i _ (ReverseRead.erased p i)
      (StrictChoice.lower_pos p i)⟩⟩

theorem neither_turn_cost_monotone :
    (¬ ∀ x : H, J (U x) ≤ J x) ∧ (¬ ∀ x : H, J (V x) ≤ J x) := by
  obtain ⟨⟨x,hx⟩,⟨z,hz⟩⟩ := each_turn_falls_on_some_input p i
  constructor
  · intro hm
    have h := ConflictDynamics.constant_on_six p U J (first_square p) hm x
    rw [h] at hx
    exact TreeR.lt_irrefl _ hx
  · intro hm
    have h := ConflictDynamics.constant_on_six p V J (second_square p i) hm z
    rw [h] at hz
    exact TreeR.lt_irrefl _ hz

end LocalStar.Rootless.ProspectiveConflict
