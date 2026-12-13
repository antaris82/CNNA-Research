import Rootless_Global.G329SectorAmplitudeFactorization

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Exact finite-coordinate parameter type for the selected-sector model,
    instead of the ambient infinite function type `TreeN → QStar`. -/
def OmegaFiniteSectorAmplitude (b : TreeN) : Type :=
  Child (TreeN.succ (TreeN.succ b)) → QStar

/-- Extend a finite selected amplitude table by zero outside the selected
    labels.  This operation does not require a global choice of b. -/
def omegaFiniteSectorAmplitudeExtend (b : TreeN)
    (A : OmegaFiniteSectorAmplitude b) (c : TreeN) : QStar :=
  if h : TreeN.PathLT c (TreeN.succ (TreeN.succ b)) then A ⟨c, h⟩ else 𝟘

/-- Restrict an ambient amplitude function to its actually selected labels. -/
def omegaFiniteSectorAmplitudeTable (b : TreeN)
    (A : TreeN → QStar) : OmegaFiniteSectorAmplitude b :=
  fun c => A c.idx

/-- Extending and then restricting a finite table loses no information. -/
theorem omegaFiniteSectorAmplitudeTable_extend (b : TreeN)
    (A : OmegaFiniteSectorAmplitude b) :
    omegaFiniteSectorAmplitudeTable b (omegaFiniteSectorAmplitudeExtend b A) = A := by
  funext c
  cases c with
  | mk idx h =>
    change (if h' : TreeN.PathLT idx (TreeN.succ (TreeN.succ b))
      then A ⟨idx, h'⟩ else 𝟘) = A ⟨idx, h⟩
    rw [dite_eq_left h]

/-- The finite zero-extension is additive, even though it is implemented
    by a dependent case split on the selected child index. -/
theorem omegaFiniteSectorAmplitudeExtend_add (b : TreeN)
    (A B : OmegaFiniteSectorAmplitude b) :
    omegaFiniteSectorAmplitudeExtend b (fun c => A c + B c) =
      (fun c => omegaFiniteSectorAmplitudeExtend b A c +
        omegaFiniteSectorAmplitudeExtend b B c) := by
  funext c
  unfold omegaFiniteSectorAmplitudeExtend
  by_cases hc : TreeN.PathLT c (TreeN.succ (TreeN.succ b))
  · simp only [dite_eq_left hc]
  · simp only [dite_eq_right hc, zero_add]

/-- The finite-table restriction is surjective, with an explicit zero
    extension rather than a choice principle. -/
theorem omegaFiniteSectorAmplitudeTable_surjective (b : TreeN) :
    Function.Surjective (omegaFiniteSectorAmplitudeTable b) := by
  intro A
  exact ⟨omegaFiniteSectorAmplitudeExtend b A,
    omegaFiniteSectorAmplitudeTable_extend b A⟩

/-- Equality of finite tables is precisely the existing selected-coordinate
    equivalence relation. -/
theorem omegaSectorAmplitudesAgree_iff_table_eq
    (b : TreeN) (A B : TreeN → QStar) :
    OmegaSectorAmplitudesAgree b A B ↔
      omegaFiniteSectorAmplitudeTable b A =
      omegaFiniteSectorAmplitudeTable b B := by
  constructor
  · intro h
    funext c
    exact h c.idx c.lt
  · intro h c hc
    have hc' := congrArg (fun t : OmegaFiniteSectorAmplitude b =>
      t ⟨c, hc⟩) h
    exact hc'

/-- A fixed finite-dimensional pullback of the actual solved finite DtN
    forms.  The finite terminal set inside the definition still depends on n. -/
def omegaFiniteSectorDtNForm (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B : OmegaFiniteSectorAmplitude b) : TreeR QStar :=
  omegaFixedSectorDtNForm b z label hl a n
    (omegaFiniteSectorAmplitudeExtend b A)
    (omegaFiniteSectorAmplitudeExtend b B)

/-- The finite pullback inherits exact symmetry. -/
theorem omegaFiniteSectorDtNForm_comm (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B : OmegaFiniteSectorAmplitude b) :
    omegaFiniteSectorDtNForm b z label hl a n A B =
      omegaFiniteSectorDtNForm b z label hl a n B A :=
  omegaFixedSectorDtNForm_comm b z label hl a n _ _

/-- Actual additivity of the finite-dimensional pulled-back form, not
    just additivity of its ambient infinite-coordinate presentation. -/
theorem omegaFiniteSectorDtNForm_add_left (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B C : OmegaFiniteSectorAmplitude b) :
    omegaFiniteSectorDtNForm b z label hl a n (fun c => A c + B c) C =
      omegaFiniteSectorDtNForm b z label hl a n A C +
        omegaFiniteSectorDtNForm b z label hl a n B C := by
  unfold omegaFiniteSectorDtNForm
  rw [omegaFiniteSectorAmplitudeExtend_add]
  exact omegaFixedSectorDtNForm_add_left b z label hl a n _ _ _

theorem omegaFiniteSectorDtNForm_add_right (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (a : OmegaNode TreeN.zero) (n : TreeN)
    (A B C : OmegaFiniteSectorAmplitude b) :
    omegaFiniteSectorDtNForm b z label hl a n A (fun c => B c + C c) =
      omegaFiniteSectorDtNForm b z label hl a n A B +
        omegaFiniteSectorDtNForm b z label hl a n A C := by
  unfold omegaFiniteSectorDtNForm
  rw [omegaFiniteSectorAmplitudeExtend_add]
  exact omegaFixedSectorDtNForm_add_right b z label hl a n _ _ _

/-- Its mixed evaluations converge on the SAME fixed finite parameter type. -/
theorem omegaFiniteSectorDtNForm_converges (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (a : OmegaNode TreeN.zero)
    (A B : OmegaFiniteSectorAmplitude b) :
    TreeR.ConvergesTo (fun n => omegaFiniteSectorDtNForm b z label hl a n A B)
      (omegaBalancedCrossEnergy b z label hl
        (omegaFiniteSectorAmplitudeExtend b A)
        (omegaFiniteSectorAmplitudeExtend b B)) :=
  omegaFixedSectorDtNForm_converges b z label hl a _ _

/-- The ambient infinite-coordinate form is the pullback of the genuinely
    finite table form along the actual restriction. -/
theorem omegaFixedSectorDtNForm_finiteFactor
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (a : OmegaNode TreeN.zero) (n : TreeN) (A B : TreeN → QStar) :
    omegaFixedSectorDtNForm b z label hl a n A B =
      omegaFiniteSectorDtNForm b z label hl a n
        (omegaFiniteSectorAmplitudeTable b A)
        (omegaFiniteSectorAmplitudeTable b B) := by
  have hA : OmegaSectorAmplitudesAgree b A
      (omegaFiniteSectorAmplitudeExtend b (omegaFiniteSectorAmplitudeTable b A)) := by
    intro c hc
    unfold omegaFiniteSectorAmplitudeExtend omegaFiniteSectorAmplitudeTable
    rw [dite_eq_left hc]
  have hB : OmegaSectorAmplitudesAgree b B
      (omegaFiniteSectorAmplitudeExtend b (omegaFiniteSectorAmplitudeTable b B)) := by
    intro c hc
    unfold omegaFiniteSectorAmplitudeExtend omegaFiniteSectorAmplitudeTable
    rw [dite_eq_left hc]
  exact omegaFixedSectorDtNForm_factor_both b z label hl a n A _ B _ hA hB

end Rootless
end LocalStar
