import Phase3_0229.CL227ReverseRead
import Phase3_0088.NamedGalerkinDensity

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace LocalStar.Rootless.ChildReadObstruction

open JoinedStar JoinedMean SharedTicks MeanResponse StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "I" => Child (r248Arity o)
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ReverseRead.lost
local notation "t" => omegaRealTwo

def positiveInput (p : N) (i : I) := A p (z p i) (L p i)
def negativeInput (p : N) (i : I) := A p (z p i) (G p (L p i))
def nextRead (p : N) (i : I) (x : H p) := keep p i (W1 p i x)

private theorem eq_of_neg_eq {r : TreeR QStar} (h : r = -r) : r = 𝟘 := by
  have hh : t*r = 𝟘 := by
    rw [omegaRealTwo_mul_eq_add]
    exact (congrArg (fun w => r+w) h).trans (add_neg_cancel _)
  exact TreeR.mul_left_cancel_of_ne Interleave.two_ne (hh.trans (mul_zero t).symm)

private theorem neg_zero (p : N) : G p (Z p) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,CRing.neg_zero]

theorem common (p : N) (i : I) :
    keep p i (positiveInput p i) = z p i ∧ keep p i (negativeInput p i) = z p i := by
  rw [positiveInput,negativeInput,Interleave.keep_add,Interleave.keep_add,retained,
    Interleave.keep_neg,ReverseRead.erased,neg_zero,omegaHaarCompletion_add_zero]
  exact ⟨rfl,rfl⟩

theorem orthogonal (p : N) (i : I) : B p (z p i) (L p i) = 𝟘 := by
  have he : B p (first p (z p i)) (first p (L p i)) = B p (z p i) (L p i) := by
    unfold first triple W0
    rw [StarPeriod.turn_pair,StarPeriod.turn_pair,StarPeriod.turn_pair]
  have hz : first p (z p i) = z p i := z_first p i
  rw [hz,ReverseRead.negative,omegaHaarCompletion_pair_neg_right] at he
  exact eq_of_neg_eq he.symm

theorem equal_energy (p : N) (i : I) :
    E p (positiveInput p i) = E p (negativeInput p i) := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,positiveInput,negativeInput]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,orthogonal,
    omegaHaarCompletion_pair_comm p (L p i) (z p i),zero_add,CRing.neg_zero,neg_neg]

private theorem child_add (p : N) (i : I) (x w : H p) :
    W1 p i (A p x w) = A p (W1 p i x) (W1 p i w) := by
  unfold W1
  rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]

private theorem child_neg (p : N) (i : I) (x : H p) :
    W1 p i (G p x) = G p (W1 p i x) := by
  unfold W1
  rw [omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]

theorem translated (p : N) (i : I) (x : H p) :
    nextRead p i (A p (z p i) x) = A p (z p i) (nextRead p i x) := by
  unfold nextRead
  rw [child_add,show W1 p i (z p i) = z p i from second_stays p i old,
    Interleave.keep_add,retained]

theorem distinct (p : N) (i : I) : nextRead p i (positiveInput p i) ≠ nextRead p i (negativeInput p i) := by
  intro h
  unfold positiveInput negativeInput at h
  rw [translated,translated] at h
  let u := nextRead p i (L p i)
  have hneg : nextRead p i (G p (L p i)) = G p u := by
    unfold nextRead u
    rw [child_neg,Interleave.keep_neg]
    rfl
  rw [hneg] at h
  apply ReverseRead.recovered p i
  apply omegaHaarCompletion_pair_ext p
  intro v
  have hh := congrArg (B p v) h
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_right] at hh
  rw [omegaHaarCompletion_pair_zero_right]
  exact eq_of_neg_eq (add_left_cancel hh)

theorem reference (p : N) (i : I) (x : H p) :
    B p (z p i) (nextRead p i x) = B p (z p i) x := by
  have h : B p (W1 p i (z p i)) (W1 p i x) = B p (z p i) x := by
    unfold W1
    rw [r252_rebase_pair,StarPeriod.turn_pair,r252_rebase_pair]
  rw [show W1 p i (z p i) = z p i from second_stays p i old] at h
  rw [nextRead,JoinedMean.read p i _ _ ⟨z_first p i,z_second p i⟩,h]

theorem reference_pair (p : N) (i : I) :
    B p (z p i) (nextRead p i (positiveInput p i)) = 𝟙 ∧
    B p (z p i) (nextRead p i (negativeInput p i)) = 𝟙 := by
  rw [reference,reference,positiveInput,negativeInput,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,z_unit,orthogonal,
    CRing.neg_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem not_opposite (p : N) (i : I) :
    nextRead p i (positiveInput p i) ≠ G p (nextRead p i (negativeInput p i)) := by
  obtain ⟨h,g⟩ := reference_pair p i
  intro e
  rw [e,omegaHaarCompletion_pair_neg_right,g] at h
  exact (TreeR.not_lt_of_le (by rw [eq_of_neg_eq h.symm]; exact TreeR.le_refl _)) TreeR.zero_lt_one

theorem no_phase_update (p : N) (i : I) : ¬ ∃ f : H p → TreeR QStar → H p,
    ∀ x, nextRead p i x = f (keep p i x) (E p x) ∨
      nextRead p i x = G p (f (keep p i x) (E p x)) := by
  rintro ⟨f,h⟩
  have ha := h (positiveInput p i)
  have hb := h (negativeInput p i)
  rw [(common p i).left,equal_energy] at ha
  rw [(common p i).right] at hb
  have hn (x : H p) : G p (G p x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
  rcases ha with a|a <;> rcases hb with b|b
  · exact distinct p i (a.trans b.symm)
  · apply not_opposite p i
    rw [a,b,hn]
  · apply not_opposite p i
    rw [a,b]
  · exact distinct p i (a.trans b.symm)

theorem one_read_budget (p : N) (i : I) (e : TreeR QStar) (f : H p → TreeR QStar → H p)
    (h : ∀ x, r73HaarSqDist p (nextRead p i x) (f (keep p i x) (E p x)) ≤ e) :
    r73HaarSqDist p (nextRead p i (positiveInput p i)) (nextRead p i (negativeInput p i))
      ≤ t*e + t*e := by
  have ha := h (positiveInput p i)
  have hb := h (negativeInput p i)
  rw [(common p i).left,equal_energy] at ha
  rw [(common p i).right] at hb
  exact TreeR.le_trans (p3cl_sqDist_triangle p _ _ _)
    (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ha)
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hb))

end LocalStar.Rootless.ChildReadObstruction
