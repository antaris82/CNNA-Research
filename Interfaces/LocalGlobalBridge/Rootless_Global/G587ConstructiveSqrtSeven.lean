import Rootless_Global.G283ConstructiveSqrtFive

open CSR CRing TField TOField ListOps TreeR
open TreeN (PathLE PathLT succ)

namespace LocalStar
namespace Rootless

def r162ThreeQ : QStar := 𝟙 + 𝟙 + 𝟙

def r162SevenQ : QStar := r162ThreeQ * r162ThreeQ + -(𝟙 + 𝟙)

def r162SqrtSevenDefect (x : QStar) : QStar :=
  x + -(r162SevenQ * inv x)

def r162SqrtSevenStep (x : QStar) : QStar :=
  x + -(omegaHalfQ * r162SqrtSevenDefect x)

theorem r162SqrtSevenStep_square (x : QStar) (hx : x ≠ 𝟘) :
    r162SqrtSevenStep x * r162SqrtSevenStep x +
      -((omegaHalfQ * r162SqrtSevenDefect x) *
        (omegaHalfQ * r162SqrtSevenDefect x)) = r162SevenQ := by
  have hplus : r162SqrtSevenStep x + omegaHalfQ * r162SqrtSevenDefect x = x := by
    unfold r162SqrtSevenStep
    rw [add_assoc, neg_add_cancel, add_zero]
  have hminus : r162SqrtSevenStep x + -(omegaHalfQ * r162SqrtSevenDefect x) =
      r162SevenQ * inv x := by
    unfold r162SqrtSevenStep
    rw [add_assoc, ← neg_add, omegaHalfQ_add]
    unfold r162SqrtSevenDefect
    rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [← omegaQ_diff_squares, hplus, hminus, mul_left_comm,
    LocalStar.mul_inv_self hx, mul_one]

theorem r162SqrtSevenStep_defect (x : QStar) (hx : x ≠ 𝟘)
    (hy : r162SqrtSevenStep x ≠ 𝟘) :
    r162SqrtSevenDefect (r162SqrtSevenStep x) =
      inv (r162SqrtSevenStep x) *
        ((omegaHalfQ * r162SqrtSevenDefect x) *
          (omegaHalfQ * r162SqrtSevenDefect x)) := by
  have hsq := r162SqrtSevenStep_square x hx
  have h5 : r162SevenQ = r162SqrtSevenStep x * r162SqrtSevenStep x +
      -((omegaHalfQ * r162SqrtSevenDefect x) *
        (omegaHalfQ * r162SqrtSevenDefect x)) := hsq.symm
  have hy1 : inv (r162SqrtSevenStep x) *
      (r162SqrtSevenStep x * r162SqrtSevenStep x) = r162SqrtSevenStep x :=
    LocalStar.inv_mul_mul_self hy
  have hprod : r162SevenQ * inv (r162SqrtSevenStep x) =
      r162SqrtSevenStep x + -(inv (r162SqrtSevenStep x) *
        ((omegaHalfQ * r162SqrtSevenDefect x) *
          (omegaHalfQ * r162SqrtSevenDefect x))) := by
    rw [mul_comm r162SevenQ, h5, CRing.mul_sub, hy1]
  change r162SqrtSevenStep x + -(r162SevenQ * inv (r162SqrtSevenStep x)) = _
  rw [hprod, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

def R162SqrtSevenInv (n : TreeN) (x : QStar) : Prop :=
  𝟙 + eps (K := QStar) n ≤ x ∧
    𝟘 ≤ r162SqrtSevenDefect x ∧ r162SqrtSevenDefect x ≤ eps n

theorem r162SqrtSevenInv_pos {n : TreeN} {x : QStar}
    (h : R162SqrtSevenInv n x) : 𝟘 < x :=
  lt_of_lt_of_le zero_lt_one
    (le_trans (le_add_of_nonneg_right (eps_nonneg n)) h.1)

theorem r162SqrtSevenInv_half {n : TreeN} {x : QStar}
    (h : R162SqrtSevenInv n x) :
    𝟘 ≤ omegaHalfQ * r162SqrtSevenDefect x ∧
      omegaHalfQ * r162SqrtSevenDefect x ≤ eps (succ n) := by
  constructor
  · exact mul_nonneg omegaHalfQ_nonneg h.2.1
  · rw [← omegaHalfQ_eps n]
    exact mul_le_mul_of_nonneg_left omegaHalfQ_nonneg h.2.2

theorem r162SqrtSevenInv_step {n : TreeN} {x : QStar}
    (h : R162SqrtSevenInv n x) :
    R162SqrtSevenInv (succ n) (r162SqrtSevenStep x) := by
  have hx : x ≠ 𝟘 := LocalStar.ne_zero_of_pos (r162SqrtSevenInv_pos h)
  obtain ⟨ht0, ht1⟩ := r162SqrtSevenInv_half h
  have hlow : 𝟙 + eps (K := QStar) (succ n) ≤ r162SqrtSevenStep x := by
    unfold r162SqrtSevenStep
    have h1 : 𝟙 + eps (K := QStar) n + -eps (succ n) ≤
        x + -(omegaHalfQ * r162SqrtSevenDefect x) :=
      add_le_add h.1 (neg_le_neg ht1)
    have h2 : (𝟙 : QStar) + eps n + -eps (succ n) = 𝟙 + eps (succ n) := by
      rw [← eps_succ_add n, ← add_assoc, CRing.add_sub_cancel_right]
    rw [h2] at h1
    exact h1
  have hypos : 𝟘 < r162SqrtSevenStep x :=
    lt_of_lt_of_le zero_lt_one
      (le_trans (le_add_of_nonneg_right (eps_nonneg (succ n))) hlow)
  have hy : r162SqrtSevenStep x ≠ 𝟘 := LocalStar.ne_zero_of_pos hypos
  have hone : (𝟙 : QStar) ≤ r162SqrtSevenStep x :=
    le_trans (le_add_of_nonneg_right (eps_nonneg (succ n))) hlow
  have hinv1 : inv (r162SqrtSevenStep x) ≤ 𝟙 := by
    have hi := inv_le_inv (zero_lt_one (K := QStar)) hone
    rw [inv_one] at hi
    exact hi
  have hinv0 : 𝟘 ≤ inv (r162SqrtSevenStep x) := le_of_lt (inv_pos hypos)
  have htle1 : omegaHalfQ * r162SqrtSevenDefect x ≤ 𝟙 :=
    le_trans ht1 (eps_le_one (succ n))
  have hsq0 : 𝟘 ≤ (omegaHalfQ * r162SqrtSevenDefect x) *
      (omegaHalfQ * r162SqrtSevenDefect x) := mul_nonneg ht0 ht0
  have hsq1 : (omegaHalfQ * r162SqrtSevenDefect x) *
      (omegaHalfQ * r162SqrtSevenDefect x) ≤ eps (succ n) := by
    have ha := mul_le_mul_of_nonneg_left ht0 htle1
    rw [mul_one] at ha
    exact le_trans ha ht1
  refine ⟨hlow, ?_, ?_⟩
  · rw [r162SqrtSevenStep_defect x hx hy]
    exact mul_nonneg hinv0 hsq0
  · rw [r162SqrtSevenStep_defect x hx hy]
    have hb := mul_le_mul_of_nonneg_right hsq0 hinv1
    rw [one_mul] at hb
    exact le_trans hb hsq1

def r162SqrtSevenStart : QStar := r162ThreeQ

def r162SqrtSevenSeq : TreeN → QStar
  | [] => r162SqrtSevenStart
  | _ :: n => r162SqrtSevenStep (r162SqrtSevenSeq n)

theorem r162SqrtSevenSeq_succ (n : TreeN) :
    r162SqrtSevenSeq (succ n) = r162SqrtSevenStep (r162SqrtSevenSeq n) := rfl

theorem r162Three_pos : (𝟘 : QStar) < r162ThreeQ := by
  exact lt_of_lt_of_le zero_lt_one (le_trans (le_add_of_nonneg_right zero_le_one)
    (le_add_of_nonneg_right zero_le_one))

theorem r162SqrtSevenStart_defect :
    r162SqrtSevenDefect r162SqrtSevenStart = (𝟙 + 𝟙) * inv r162ThreeQ := by
  have hn : r162ThreeQ ≠ 𝟘 := LocalStar.ne_zero_of_pos r162Three_pos
  unfold r162SqrtSevenDefect r162SqrtSevenStart r162SevenQ
  rw [right_distrib,neg_mul,mul_assoc,LocalStar.mul_inv_self hn,mul_one,
    neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem r162SqrtSevenInv_start :
    R162SqrtSevenInv TreeN.zero r162SqrtSevenStart := by
  have hi0 : (𝟘 : QStar) ≤ inv r162ThreeQ := le_of_lt (inv_pos r162Three_pos)
  have htwo : (𝟙 : QStar) + 𝟙 ≤ r162ThreeQ := le_add_of_nonneg_right zero_le_one
  have hprod := mul_le_mul_of_nonneg_right hi0 htwo
  rw [LocalStar.mul_inv_self (LocalStar.ne_zero_of_pos r162Three_pos)] at hprod
  refine ⟨?_,?_,?_⟩
  · rw [eps_zero]
    exact htwo
  · rw [r162SqrtSevenStart_defect]
    exact mul_nonneg (le_trans zero_le_one (le_add_of_nonneg_right zero_le_one)) hi0
  · rw [r162SqrtSevenStart_defect,eps_zero]
    exact hprod

theorem r162SqrtSevenSeq_inv :
    ∀ n : TreeN, R162SqrtSevenInv n (r162SqrtSevenSeq n)
  | [] => r162SqrtSevenInv_start
  | _ :: n => r162SqrtSevenInv_step (r162SqrtSevenSeq_inv n)

theorem r162SqrtSevenSeq_antitone_step (n : TreeN) :
    r162SqrtSevenSeq (succ n) ≤ r162SqrtSevenSeq n := by
  have ht := (r162SqrtSevenInv_half (r162SqrtSevenSeq_inv n)).1
  have h := add_le_add_left (r162SqrtSevenSeq n) (neg_le_neg ht)
  rw [neg_zero, add_zero] at h
  exact h

theorem r162SqrtSevenSeq_shift_step (n : TreeN) :
    r162SqrtSevenSeq n + -eps (K := QStar) n ≤
      r162SqrtSevenSeq (succ n) + -eps (succ n) := by
  have ht := (r162SqrtSevenInv_half (r162SqrtSevenSeq_inv n)).2
  have h := add_le_add
    (add_le_add_left (r162SqrtSevenSeq n) (neg_le_neg ht))
    (le_refl (-eps (K := QStar) (succ n)))
  rw [add_assoc, ← neg_add, eps_succ_add] at h
  exact h

theorem r162SqrtSevenSeq_window {n m : TreeN} (hnm : PathLE n m) :
    𝟘 ≤ r162SqrtSevenSeq n + -r162SqrtSevenSeq m ∧
      r162SqrtSevenSeq n + -r162SqrtSevenSeq m ≤ eps n := by
  obtain ⟨k, hk⟩ := TreeN.exists_of_le hnm
  rw [hk]
  constructor
  · have ha := omegaQ_mono_of_step (fun j => -r162SqrtSevenSeq j)
      (fun j => neg_le_neg (r162SqrtSevenSeq_antitone_step j)) n k
    have hb := add_le_add_left (r162SqrtSevenSeq n) ha
    rw [add_neg_cancel] at hb
    exact hb
  · have ha := omegaQ_mono_of_step
      (fun j => r162SqrtSevenSeq j + -eps (K := QStar) j)
      r162SqrtSevenSeq_shift_step n k
    have hb : r162SqrtSevenSeq n + -eps (K := QStar) n ≤
        r162SqrtSevenSeq (n + k) :=
      le_trans ha (by
        have hc := add_le_add_left (r162SqrtSevenSeq (n + k))
          (neg_le_neg (eps_nonneg (K := QStar) (n + k)))
        rw [neg_zero, add_zero] at hc
        exact hc)
    have hd := add_le_add_right (eps (K := QStar) n) hb
    rw [add_assoc, neg_add_cancel, add_zero] at hd
    have he := add_le_add_right (-r162SqrtSevenSeq (n + k)) hd
    rw [add_comm (r162SqrtSevenSeq (n + k)) (eps n),
      CRing.add_sub_cancel_right] at he
    exact he

theorem r162SqrtSevenSeq_regular : IsRegular r162SqrtSevenSeq := by
  intro m n
  cases TreeN.le_or_lt m n with
  | inl hmn =>
      obtain ⟨h0, h1⟩ := r162SqrtSevenSeq_window hmn
      rw [abs_of_zero_le h0]
      exact le_trans h1 (le_add_of_nonneg_right (eps_nonneg n))
  | inr hnm =>
      obtain ⟨h0, h1⟩ := r162SqrtSevenSeq_window (TreeN.le_of_lt hnm)
      rw [abs_sub_comm, abs_of_zero_le h0, add_comm (eps (K := QStar) m)]
      exact le_trans h1 (le_add_of_nonneg_right (eps_nonneg m))

def r162SqrtSevenCSeq : CSeq QStar :=
  ⟨r162SqrtSevenSeq, succ, isModulus_of_isRegular r162SqrtSevenSeq_regular⟩

def r162SqrtSevenReal : TreeR QStar := mkR r162SqrtSevenCSeq

theorem r162SqrtSevenReal_square :
    r162SqrtSevenReal * r162SqrtSevenReal = TreeR.ofQ r162SevenQ := by
  change mkR (mulSeq r162SqrtSevenCSeq r162SqrtSevenCSeq) =
    mkR (constSeq r162SevenQ)
  apply mkR_sound
  intro k
  refine ⟨succ k, ?_⟩
  intro n hn
  obtain ⟨j, hj⟩ := TreeN.exists_of_lt (TreeN.lt_of_succ_le hn)
  rw [hj, TreeN.add_succ]
  change abs (r162SqrtSevenSeq (succ (k + j)) * r162SqrtSevenSeq (succ (k + j)) +
    -r162SevenQ) ≤ eps k
  have hI := r162SqrtSevenSeq_inv (k + j)
  have hx : r162SqrtSevenSeq (k + j) ≠ 𝟘 :=
    LocalStar.ne_zero_of_pos (r162SqrtSevenInv_pos hI)
  obtain ⟨ht0, ht1⟩ := r162SqrtSevenInv_half hI
  have hsq := r162SqrtSevenStep_square (r162SqrtSevenSeq (k + j)) hx
  have hval : r162SqrtSevenSeq (succ (k + j)) * r162SqrtSevenSeq (succ (k + j)) +
      -r162SevenQ =
      (omegaHalfQ * r162SqrtSevenDefect (r162SqrtSevenSeq (k + j))) *
        (omegaHalfQ * r162SqrtSevenDefect (r162SqrtSevenSeq (k + j))) := by
    rw [r162SqrtSevenSeq_succ]
    have e : -r162SevenQ = -(r162SqrtSevenStep (r162SqrtSevenSeq (k + j)) *
        r162SqrtSevenStep (r162SqrtSevenSeq (k + j)) +
        -((omegaHalfQ * r162SqrtSevenDefect (r162SqrtSevenSeq (k + j))) *
          (omegaHalfQ * r162SqrtSevenDefect (r162SqrtSevenSeq (k + j))))) :=
      congrArg (fun t => -t) hsq.symm
    rw [e, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  rw [hval, abs_of_zero_le (mul_nonneg ht0 ht0)]
  have htle1 : omegaHalfQ * r162SqrtSevenDefect (r162SqrtSevenSeq (k + j)) ≤ 𝟙 :=
    le_trans ht1 (eps_le_one (succ (k + j)))
  have ha := mul_le_mul_of_nonneg_left ht0 htle1
  rw [mul_one] at ha
  exact le_trans (le_trans ha ht1)
    (eps_le_eps (TreeN.le_trans (TreeN.le_add k j) (TreeN.le_succ (k + j))))

theorem r162SqrtSevenReal_lower : (𝟙 : TreeR QStar) ≤ r162SqrtSevenReal := by
  have hs := TreeR.ofQ_seq_converges r162SqrtSevenCSeq
  apply omegaConverges_le_of_pointwise (fun _ => (𝟙 : TreeR QStar)) _ _ _ (TreeR.ofQ_seq_converges (constSeq (𝟙 : QStar))) hs
  intro n
  have h := (r162SqrtSevenSeq_inv n).1
  have h1 : (𝟙 : QStar) ≤ r162SqrtSevenSeq n :=
    le_trans (le_add_of_nonneg_right (eps_nonneg n)) h
  exact TreeR.ofQ_le_ofQ h1

theorem r162SqrtSevenReal_pos : (𝟘 : TreeR QStar) < r162SqrtSevenReal := by
  have hp : (𝟘 : TreeR QStar) < 𝟙 := TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))
  exact TreeR.lt_of_lt_of_le hp r162SqrtSevenReal_lower

theorem r162SevenQ_eq_natCast : r162SevenQ = natCast (K := QStar)
    (succ (succ (succ (succ (succ (succ (succ TreeN.zero))))))) := by
  change r162SevenQ = 𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + 𝟘))))))
  unfold r162SevenQ r162ThreeQ
  simp only [left_distrib,mul_one,neg_add]
  simp only [← add_assoc,CRing.add_sub_cancel_right,add_zero]

theorem r162SevenQ_pos : (𝟘 : QStar) < r162SevenQ := by
  rw [r162SevenQ_eq_natCast]
  exact natCast_pos (TreeN.zero_lt_succ _)

def r162SqrtSevenInverse : TreeR QStar := TreeR.ofQ (inv r162SevenQ) * r162SqrtSevenReal

theorem r162SqrtSevenInverse_right : r162SqrtSevenReal * r162SqrtSevenInverse = 𝟙 := by
  unfold r162SqrtSevenInverse
  rw [mul_left_comm,r162SqrtSevenReal_square,← TreeR.ofQ_mul,
    LocalStar.inv_mul_self (LocalStar.ne_zero_of_pos r162SevenQ_pos),TreeR.ofQ_one]


def r162EightQ : QStar := r162SevenQ + 𝟙

theorem r162EightQ_pos : (𝟘 : QStar) < r162EightQ :=
  lt_of_lt_of_le r162SevenQ_pos (le_add_of_nonneg_right zero_le_one)

def r162SevenNormalizer : TreeR QStar := TreeR.ofQ r162EightQ * r162SqrtSevenInverse

theorem r162SqrtSevenInverse_square :
    (r162SqrtSevenInverse*r162SqrtSevenInverse)*TreeR.ofQ r162SevenQ = 𝟙 := by
  rw [← r162SqrtSevenReal_square]
  calc
    (r162SqrtSevenInverse*r162SqrtSevenInverse)*(r162SqrtSevenReal*r162SqrtSevenReal) =
        (r162SqrtSevenReal*r162SqrtSevenInverse)*(r162SqrtSevenReal*r162SqrtSevenInverse) := by
      simp only [mul_comm,mul_left_comm]
    _ = 𝟙 := by rw [r162SqrtSevenInverse_right,one_mul]

theorem r162SevenNormalizer_normalizes :
    (r162SevenNormalizer*r162SevenNormalizer)*
      TreeR.ofQ (r162SevenQ*inv (r162EightQ*r162EightQ)) = 𝟙 := by
  have hn := LocalStar.ne_zero_of_pos r162EightQ_pos
  have hi : TreeR.ofQ r162EightQ*TreeR.ofQ (inv r162EightQ) = (𝟙 : TreeR QStar) := by
    rw [← TreeR.ofQ_mul,LocalStar.mul_inv_self hn,TreeR.ofQ_one]
  unfold r162SevenNormalizer
  rw [inv_mul_distrib hn hn,TreeR.ofQ_mul,TreeR.ofQ_mul]
  calc
    (TreeR.ofQ r162EightQ*r162SqrtSevenInverse)*(TreeR.ofQ r162EightQ*r162SqrtSevenInverse)*
        (TreeR.ofQ r162SevenQ*(TreeR.ofQ (inv r162EightQ)*TreeR.ofQ (inv r162EightQ))) =
        (TreeR.ofQ r162EightQ*TreeR.ofQ (inv r162EightQ))*
          (TreeR.ofQ r162EightQ*TreeR.ofQ (inv r162EightQ))*
          ((r162SqrtSevenInverse*r162SqrtSevenInverse)*TreeR.ofQ r162SevenQ) := by
      simp only [mul_assoc,mul_comm,mul_left_comm]
    _ = 𝟙 := by rw [hi,one_mul,r162SqrtSevenInverse_square,one_mul]


theorem r162SqrtSevenInverse_pos : (𝟘 : TreeR QStar) < r162SqrtSevenInverse :=
  TreeR.mul_pos (TreeR.ofQ_lt_ofQ (inv_pos r162SevenQ_pos)) r162SqrtSevenReal_pos

theorem r162SevenNormalizer_pos : (𝟘 : TreeR QStar) < r162SevenNormalizer :=
  TreeR.mul_pos (TreeR.ofQ_lt_ofQ r162EightQ_pos) r162SqrtSevenInverse_pos


end Rootless
end LocalStar
