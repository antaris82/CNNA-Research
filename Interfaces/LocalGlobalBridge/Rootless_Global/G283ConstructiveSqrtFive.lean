import LocalStar.FiveNonSquare
import Rootless_Global.G0j36ConstructiveLimitPotential

open CSR CRing TField TOField ListOps TreeR
open TreeN (PathLE PathLT succ)

namespace LocalStar
namespace Rootless

/-! # G283 — A constructive real square root of five  -/

/-- One half in `QStar`. -/
def omegaHalfQ : QStar := inv (𝟙 + 𝟙)

theorem omegaHalfQ_nonneg : (𝟘 : QStar) ≤ omegaHalfQ :=
  le_of_lt (inv_pos (lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right zero_le_one)))

/-- `½·(t + t) = t`. -/
theorem omegaHalfQ_double (t : QStar) : omegaHalfQ * (t + t) = t := by
  unfold omegaHalfQ
  rw [← LocalStar.two_mul' t]
  exact LocalStar.inv_mul_mul_self (LocalStar.two_ne_zero' (K := QStar))

/-- `½·t + ½·t = t`. -/
theorem omegaHalfQ_add (t : QStar) : omegaHalfQ * t + omegaHalfQ * t = t := by
  rw [← left_distrib]
  exact omegaHalfQ_double t

/-- `½·eps n = eps (n+1)`. -/
theorem omegaHalfQ_eps (n : TreeN) :
    omegaHalfQ * eps (K := QStar) n = eps (succ n) := by
  rw [← eps_succ_add n]
  exact omegaHalfQ_double _

/-- Defect `x - 5/x`. -/
def omegaSqrtFiveDefect (x : QStar) : QStar :=
  x + -(FiveSq.fiveQ * inv x)

/-- Newton step `x ↦ x - ½·(x - 5/x)`. -/
def omegaSqrtFiveStep (x : QStar) : QStar :=
  x + -(omegaHalfQ * omegaSqrtFiveDefect x)

/-- `(a + b)·(a - b) = a² - b²`. -/
theorem omegaQ_diff_squares (a b : QStar) :
    (a + b) * (a + -b) = a * a + -(b * b) := by
  rw [right_distrib, CRing.mul_sub, CRing.mul_sub, mul_comm b a,
    add_assoc, ← add_assoc (-(a * b)), neg_add_cancel, zero_add]

/-- Key identity: `y² - (½d)² = 5`. -/
theorem omegaSqrtFiveStep_square (x : QStar) (hx : x ≠ 𝟘) :
    omegaSqrtFiveStep x * omegaSqrtFiveStep x +
      -((omegaHalfQ * omegaSqrtFiveDefect x) *
        (omegaHalfQ * omegaSqrtFiveDefect x)) = FiveSq.fiveQ := by
  have hplus : omegaSqrtFiveStep x + omegaHalfQ * omegaSqrtFiveDefect x = x := by
    unfold omegaSqrtFiveStep
    rw [add_assoc, neg_add_cancel, add_zero]
  have hminus : omegaSqrtFiveStep x + -(omegaHalfQ * omegaSqrtFiveDefect x) =
      FiveSq.fiveQ * inv x := by
    unfold omegaSqrtFiveStep
    rw [add_assoc, ← neg_add, omegaHalfQ_add]
    unfold omegaSqrtFiveDefect
    rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [← omegaQ_diff_squares, hplus, hminus, mul_left_comm,
    LocalStar.mul_inv_self hx, mul_one]

/-- New defect: `y - 5/y = (1/y)·(½d)²`. -/
theorem omegaSqrtFiveStep_defect (x : QStar) (hx : x ≠ 𝟘)
    (hy : omegaSqrtFiveStep x ≠ 𝟘) :
    omegaSqrtFiveDefect (omegaSqrtFiveStep x) =
      inv (omegaSqrtFiveStep x) *
        ((omegaHalfQ * omegaSqrtFiveDefect x) *
          (omegaHalfQ * omegaSqrtFiveDefect x)) := by
  have hsq := omegaSqrtFiveStep_square x hx
  have h5 : FiveSq.fiveQ = omegaSqrtFiveStep x * omegaSqrtFiveStep x +
      -((omegaHalfQ * omegaSqrtFiveDefect x) *
        (omegaHalfQ * omegaSqrtFiveDefect x)) := hsq.symm
  have hy1 : inv (omegaSqrtFiveStep x) *
      (omegaSqrtFiveStep x * omegaSqrtFiveStep x) = omegaSqrtFiveStep x :=
    LocalStar.inv_mul_mul_self hy
  have hprod : FiveSq.fiveQ * inv (omegaSqrtFiveStep x) =
      omegaSqrtFiveStep x + -(inv (omegaSqrtFiveStep x) *
        ((omegaHalfQ * omegaSqrtFiveDefect x) *
          (omegaHalfQ * omegaSqrtFiveDefect x))) := by
    rw [mul_comm FiveSq.fiveQ, h5, CRing.mul_sub, hy1]
  change omegaSqrtFiveStep x + -(FiveSq.fiveQ * inv (omegaSqrtFiveStep x)) = _
  rw [hprod, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

/-- Invariant of the iteration at index `n`. -/
def OmegaSqrtFiveInv (n : TreeN) (x : QStar) : Prop :=
  𝟙 + eps (K := QStar) n ≤ x ∧
    𝟘 ≤ omegaSqrtFiveDefect x ∧ omegaSqrtFiveDefect x ≤ eps n

theorem omegaSqrtFiveInv_pos {n : TreeN} {x : QStar}
    (h : OmegaSqrtFiveInv n x) : 𝟘 < x :=
  lt_of_lt_of_le zero_lt_one
    (le_trans (le_add_of_nonneg_right (eps_nonneg n)) h.1)

/-- Bounds on the half defect. -/
theorem omegaSqrtFiveInv_half {n : TreeN} {x : QStar}
    (h : OmegaSqrtFiveInv n x) :
    𝟘 ≤ omegaHalfQ * omegaSqrtFiveDefect x ∧
      omegaHalfQ * omegaSqrtFiveDefect x ≤ eps (succ n) := by
  constructor
  · exact mul_nonneg omegaHalfQ_nonneg h.2.1
  · rw [← omegaHalfQ_eps n]
    exact mul_le_mul_of_nonneg_left omegaHalfQ_nonneg h.2.2

/-- The invariant is preserved. -/
theorem omegaSqrtFiveInv_step {n : TreeN} {x : QStar}
    (h : OmegaSqrtFiveInv n x) :
    OmegaSqrtFiveInv (succ n) (omegaSqrtFiveStep x) := by
  have hx : x ≠ 𝟘 := LocalStar.ne_zero_of_pos (omegaSqrtFiveInv_pos h)
  obtain ⟨ht0, ht1⟩ := omegaSqrtFiveInv_half h
  have hlow : 𝟙 + eps (K := QStar) (succ n) ≤ omegaSqrtFiveStep x := by
    unfold omegaSqrtFiveStep
    have h1 : 𝟙 + eps (K := QStar) n + -eps (succ n) ≤
        x + -(omegaHalfQ * omegaSqrtFiveDefect x) :=
      add_le_add h.1 (neg_le_neg ht1)
    have h2 : (𝟙 : QStar) + eps n + -eps (succ n) = 𝟙 + eps (succ n) := by
      rw [← eps_succ_add n, ← add_assoc, CRing.add_sub_cancel_right]
    rw [h2] at h1
    exact h1
  have hypos : 𝟘 < omegaSqrtFiveStep x :=
    lt_of_lt_of_le zero_lt_one
      (le_trans (le_add_of_nonneg_right (eps_nonneg (succ n))) hlow)
  have hy : omegaSqrtFiveStep x ≠ 𝟘 := LocalStar.ne_zero_of_pos hypos
  have hone : (𝟙 : QStar) ≤ omegaSqrtFiveStep x :=
    le_trans (le_add_of_nonneg_right (eps_nonneg (succ n))) hlow
  have hinv1 : inv (omegaSqrtFiveStep x) ≤ 𝟙 := by
    have hi := inv_le_inv (zero_lt_one (K := QStar)) hone
    rw [inv_one] at hi
    exact hi
  have hinv0 : 𝟘 ≤ inv (omegaSqrtFiveStep x) := le_of_lt (inv_pos hypos)
  have htle1 : omegaHalfQ * omegaSqrtFiveDefect x ≤ 𝟙 :=
    le_trans ht1 (eps_le_one (succ n))
  have hsq0 : 𝟘 ≤ (omegaHalfQ * omegaSqrtFiveDefect x) *
      (omegaHalfQ * omegaSqrtFiveDefect x) := mul_nonneg ht0 ht0
  have hsq1 : (omegaHalfQ * omegaSqrtFiveDefect x) *
      (omegaHalfQ * omegaSqrtFiveDefect x) ≤ eps (succ n) := by
    have ha := mul_le_mul_of_nonneg_left ht0 htle1
    rw [mul_one] at ha
    exact le_trans ha ht1
  refine ⟨hlow, ?_, ?_⟩
  · rw [omegaSqrtFiveStep_defect x hx hy]
    exact mul_nonneg hinv0 hsq0
  · rw [omegaSqrtFiveStep_defect x hx hy]
    have hb := mul_le_mul_of_nonneg_right hsq0 hinv1
    rw [one_mul] at hb
    exact le_trans hb hsq1

/-- Start value `5/2`. -/
def omegaSqrtFiveStart : QStar := FiveSq.fiveQ * omegaHalfQ

/-- The rational Newton sequence. -/
def omegaSqrtFiveSeq : TreeN → QStar
  | [] => omegaSqrtFiveStart
  | _ :: n => omegaSqrtFiveStep (omegaSqrtFiveSeq n)

theorem omegaSqrtFiveSeq_succ (n : TreeN) :
    omegaSqrtFiveSeq (succ n) = omegaSqrtFiveStep (omegaSqrtFiveSeq n) := rfl

theorem omegaHalfQ_add_self : omegaHalfQ + omegaHalfQ = 𝟙 := by
  have h := omegaHalfQ_add 𝟙
  rw [mul_one] at h
  exact h

theorem omegaSqrtFiveStart_eq : omegaSqrtFiveStart = 𝟙 + 𝟙 + omegaHalfQ := by
  unfold omegaSqrtFiveStart
  change ((𝟙 : QStar) + 𝟙 + 𝟙 + 𝟙 + 𝟙) * omegaHalfQ = _
  have h2 : ((𝟙 : QStar) + 𝟙) * omegaHalfQ = 𝟙 :=
    LocalStar.mul_inv_self (LocalStar.two_ne_zero' (K := QStar))
  rw [right_distrib, right_distrib, right_distrib, one_mul, h2,
    add_assoc 𝟙 omegaHalfQ omegaHalfQ, omegaHalfQ_add_self]

theorem omegaSqrtFiveStart_pos : (𝟘 : QStar) < omegaSqrtFiveStart := by
  rw [omegaSqrtFiveStart_eq]
  exact lt_of_lt_of_le zero_lt_one
    (le_trans (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right omegaHalfQ_nonneg))

theorem omegaSqrtFiveStart_quotient :
    FiveSq.fiveQ * inv omegaSqrtFiveStart = 𝟙 + 𝟙 := by
  have hx : omegaSqrtFiveStart ≠ 𝟘 :=
    LocalStar.ne_zero_of_pos omegaSqrtFiveStart_pos
  have h5 : ((𝟙 : QStar) + 𝟙) * omegaSqrtFiveStart = FiveSq.fiveQ := by
    unfold omegaSqrtFiveStart
    rw [mul_left_comm]
    have h2 : ((𝟙 : QStar) + 𝟙) * omegaHalfQ = 𝟙 :=
      LocalStar.mul_inv_self (LocalStar.two_ne_zero' (K := QStar))
    rw [h2, mul_one]
  rw [← h5, mul_assoc, LocalStar.mul_inv_self hx, mul_one]

theorem omegaSqrtFiveStart_defect :
    omegaSqrtFiveDefect omegaSqrtFiveStart = omegaHalfQ := by
  unfold omegaSqrtFiveDefect
  rw [omegaSqrtFiveStart_quotient, omegaSqrtFiveStart_eq,
    add_comm ((𝟙 : QStar) + 𝟙) omegaHalfQ, CRing.add_sub_cancel_right]

theorem omegaSqrtFiveInv_start :
    OmegaSqrtFiveInv TreeN.zero omegaSqrtFiveStart := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eps_zero, omegaSqrtFiveStart_eq]
    exact le_add_of_nonneg_right omegaHalfQ_nonneg
  · rw [omegaSqrtFiveStart_defect]
    exact omegaHalfQ_nonneg
  · rw [omegaSqrtFiveStart_defect, eps_zero, ← omegaHalfQ_add_self]
    exact le_add_of_nonneg_right omegaHalfQ_nonneg

theorem omegaSqrtFiveSeq_inv :
    ∀ n : TreeN, OmegaSqrtFiveInv n (omegaSqrtFiveSeq n)
  | [] => omegaSqrtFiveInv_start
  | _ :: n => omegaSqrtFiveInv_step (omegaSqrtFiveSeq_inv n)

/-- The sequence decreases. -/
theorem omegaSqrtFiveSeq_antitone_step (n : TreeN) :
    omegaSqrtFiveSeq (succ n) ≤ omegaSqrtFiveSeq n := by
  have ht := (omegaSqrtFiveInv_half (omegaSqrtFiveSeq_inv n)).1
  have h := add_le_add_left (omegaSqrtFiveSeq n) (neg_le_neg ht)
  rw [neg_zero, add_zero] at h
  exact h

/-- The shifted sequence `s n - eps n` increases. -/
theorem omegaSqrtFiveSeq_shift_step (n : TreeN) :
    omegaSqrtFiveSeq n + -eps (K := QStar) n ≤
      omegaSqrtFiveSeq (succ n) + -eps (succ n) := by
  have ht := (omegaSqrtFiveInv_half (omegaSqrtFiveSeq_inv n)).2
  have h := add_le_add
    (add_le_add_left (omegaSqrtFiveSeq n) (neg_le_neg ht))
    (le_refl (-eps (K := QStar) (succ n)))
  rw [add_assoc, ← neg_add, eps_succ_add] at h
  exact h

theorem omegaQ_mono_of_step (f : TreeN → QStar)
    (h : ∀ n, f n ≤ f (succ n)) (n : TreeN) :
    ∀ k : TreeN, f n ≤ f (n + k)
  | [] => by
      rw [show n + ([] : TreeN) = n from TreeN.add_zero n]
      exact le_refl _
  | _ :: k => by
      rw [show n + (UnitChild.only :: k : TreeN) = succ (n + k) from
        TreeN.add_succ n k]
      exact le_trans (omegaQ_mono_of_step f h n k) (h (n + k))

/-- Two-sided control for `n ≤ m`. -/
theorem omegaSqrtFiveSeq_window {n m : TreeN} (hnm : PathLE n m) :
    𝟘 ≤ omegaSqrtFiveSeq n + -omegaSqrtFiveSeq m ∧
      omegaSqrtFiveSeq n + -omegaSqrtFiveSeq m ≤ eps n := by
  obtain ⟨k, hk⟩ := TreeN.exists_of_le hnm
  rw [hk]
  constructor
  · have ha := omegaQ_mono_of_step (fun j => -omegaSqrtFiveSeq j)
      (fun j => neg_le_neg (omegaSqrtFiveSeq_antitone_step j)) n k
    have hb := add_le_add_left (omegaSqrtFiveSeq n) ha
    rw [add_neg_cancel] at hb
    exact hb
  · have ha := omegaQ_mono_of_step
      (fun j => omegaSqrtFiveSeq j + -eps (K := QStar) j)
      omegaSqrtFiveSeq_shift_step n k
    have hb : omegaSqrtFiveSeq n + -eps (K := QStar) n ≤
        omegaSqrtFiveSeq (n + k) :=
      le_trans ha (by
        have hc := add_le_add_left (omegaSqrtFiveSeq (n + k))
          (neg_le_neg (eps_nonneg (K := QStar) (n + k)))
        rw [neg_zero, add_zero] at hc
        exact hc)
    have hd := add_le_add_right (eps (K := QStar) n) hb
    rw [add_assoc, neg_add_cancel, add_zero] at hd
    have he := add_le_add_right (-omegaSqrtFiveSeq (n + k)) hd
    rw [add_comm (omegaSqrtFiveSeq (n + k)) (eps n),
      CRing.add_sub_cancel_right] at he
    exact he

/-- The sequence is regular. -/
theorem omegaSqrtFiveSeq_regular : IsRegular omegaSqrtFiveSeq := by
  intro m n
  cases TreeN.le_or_lt m n with
  | inl hmn =>
      obtain ⟨h0, h1⟩ := omegaSqrtFiveSeq_window hmn
      rw [abs_of_zero_le h0]
      exact le_trans h1 (le_add_of_nonneg_right (eps_nonneg n))
  | inr hnm =>
      obtain ⟨h0, h1⟩ := omegaSqrtFiveSeq_window (TreeN.le_of_lt hnm)
      rw [abs_sub_comm, abs_of_zero_le h0, add_comm (eps (K := QStar) m)]
      exact le_trans h1 (le_add_of_nonneg_right (eps_nonneg m))

/-- Cauchy data with explicit modulus `succ`. -/
def omegaSqrtFiveCSeq : CSeq QStar :=
  ⟨omegaSqrtFiveSeq, succ, isModulus_of_isRegular omegaSqrtFiveSeq_regular⟩

/-- The constructive real number `√5`. -/
def omegaSqrtFiveReal : TreeR QStar := mkR omegaSqrtFiveCSeq

/-- Its square is five. -/
theorem omegaSqrtFiveReal_square :
    omegaSqrtFiveReal * omegaSqrtFiveReal = TreeR.ofQ FiveSq.fiveQ := by
  change mkR (mulSeq omegaSqrtFiveCSeq omegaSqrtFiveCSeq) =
    mkR (constSeq FiveSq.fiveQ)
  apply mkR_sound
  intro k
  refine ⟨succ k, ?_⟩
  intro n hn
  obtain ⟨j, hj⟩ := TreeN.exists_of_lt (TreeN.lt_of_succ_le hn)
  rw [hj, TreeN.add_succ]
  change abs (omegaSqrtFiveSeq (succ (k + j)) * omegaSqrtFiveSeq (succ (k + j)) +
    -FiveSq.fiveQ) ≤ eps k
  have hI := omegaSqrtFiveSeq_inv (k + j)
  have hx : omegaSqrtFiveSeq (k + j) ≠ 𝟘 :=
    LocalStar.ne_zero_of_pos (omegaSqrtFiveInv_pos hI)
  obtain ⟨ht0, ht1⟩ := omegaSqrtFiveInv_half hI
  have hsq := omegaSqrtFiveStep_square (omegaSqrtFiveSeq (k + j)) hx
  have hval : omegaSqrtFiveSeq (succ (k + j)) * omegaSqrtFiveSeq (succ (k + j)) +
      -FiveSq.fiveQ =
      (omegaHalfQ * omegaSqrtFiveDefect (omegaSqrtFiveSeq (k + j))) *
        (omegaHalfQ * omegaSqrtFiveDefect (omegaSqrtFiveSeq (k + j))) := by
    rw [omegaSqrtFiveSeq_succ]
    have e : -FiveSq.fiveQ = -(omegaSqrtFiveStep (omegaSqrtFiveSeq (k + j)) *
        omegaSqrtFiveStep (omegaSqrtFiveSeq (k + j)) +
        -((omegaHalfQ * omegaSqrtFiveDefect (omegaSqrtFiveSeq (k + j))) *
          (omegaHalfQ * omegaSqrtFiveDefect (omegaSqrtFiveSeq (k + j))))) :=
      congrArg (fun t => -t) hsq.symm
    rw [e, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [hval, abs_of_zero_le (mul_nonneg ht0 ht0)]
  have htle1 : omegaHalfQ * omegaSqrtFiveDefect (omegaSqrtFiveSeq (k + j)) ≤ 𝟙 :=
    le_trans ht1 (eps_le_one (succ (k + j)))
  have ha := mul_le_mul_of_nonneg_left ht0 htle1
  rw [mul_one] at ha
  exact le_trans (le_trans ha ht1)
    (eps_le_eps (TreeN.le_trans (TreeN.le_add k j) (TreeN.le_succ (k + j))))

/-- **Irrationality.**  `√5` is not the image of any rational number. -/
theorem omegaSqrtFiveReal_irrational (q : QStar) :
    omegaSqrtFiveReal ≠ TreeR.ofQ q := by
  intro h
  have hs := omegaSqrtFiveReal_square
  rw [h, ← TreeR.ofQ_mul] at hs
  exact FiveSq.five_not_square q (TreeR.ofQ_injective hs)

end Rootless
end LocalStar
