import Phase3_0175.GenesisPolarKernel

open CSR CRing TField TOField LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "p" => ffHistoryLabelOdd
local notation "r" => ffHistoryRawEntry

theorem inv_negative (x : QStar) : inv (-x) = -inv x := by
    letI : Decidable (x = 𝟘) := decEqK _ _
    by_cases h : x = 𝟘
    · rw [h,neg_zero,inv_zero,neg_zero]
    have hn : -x ≠ 𝟘 := by
        intro he
        have h' := congrArg Neg.neg he
        rw [neg_neg,neg_zero] at h'
        exact h h'
    apply TField.mul_left_cancel' hn
    rw [mul_inv_cancel' hn,neg_mul_neg,mul_inv_cancel' h]

theorem skew (m n : TreeN) : r n m = -r m n := by
    have h (x y : QStar) : y + -x = -(x + -y) := by
        rw [neg_add,neg_neg,add_comm]
    unfold ffHistoryRawEntry
    rw [TreeN.add_comm n m,h (natCast m) (natCast n),inv_negative]
    cases hm : p m <;> cases hn : p n <;>
        simp only [Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,neg_add,neg_zero,neg_neg]

theorem adjacent (n : TreeN) :
        r (s n) n = 𝟙 + (if p n then -inv (natCast (s (s (s (n+n)))))
            else inv (natCast (s (s (s (n+n)))))) := by
    have hd : (natCast (s n) : QStar) + -natCast n = 𝟙 := by
        change 𝟙 + natCast n + -natCast n = (𝟙 : QStar)
        rw [add_assoc,add_neg_cancel,add_zero]
    have hp : p (s n) ≠ p n := by
        change (!p n) ≠ p n
        cases p n <;> exact Bool.noConfusion
    unfold ffHistoryRawEntry
    rw [ite_eq_right hp,hd,TOField.inv_one,TreeN.succ_add]

theorem adjacent_pos (n : TreeN) : (𝟘:QStar) < r (s n) n := by
    rw [adjacent]
    let t := s (s (n+n))
    have ht : (𝟘:QStar) < natCast t := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have h : (𝟙:QStar) < natCast (s t) := by
        have h' := TOField.add_lt_add_left 𝟙 ht
        rw [add_zero] at h'
        exact h'
    have h1 : (𝟘:QStar) < 𝟙 := TOField.zero_lt_one
    split
    · have h' := TOField.inv_lt_inv h1 h
      rw [TOField.inv_one] at h'
      have hn := TOField.add_lt_add_right (-inv (natCast (s t))) h'
      rw [add_neg_cancel] at hn
      exact hn
    · have h' := TOField.add_lt_add_left 𝟙 (TOField.inv_pos (TOField.lt_trans h1 h))
      rw [add_zero] at h'
      exact TOField.lt_trans h1 h'

def hilbertEntry (m n : TreeN) : QStar :=
    if p m = p n then 𝟘 else inv (natCast m + -natCast n)

theorem shift_both (m n : TreeN) : hilbertEntry (s m) (s n) = hilbertEntry m n := by
    have h : (natCast (s m) : QStar) + -natCast (s n) = natCast m + -natCast n := by
        change (𝟙 + natCast m) + -(𝟙 + natCast n) = (natCast m : QStar) + -natCast n
        rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add]
    unfold hilbertEntry
    rw [h]
    change (if (!p m) = (!p n) then _ else _) = _
    cases p m <;> cases p n <;> rfl

theorem next_sum (m n : TreeN) : r (s m) n + r m (s n) =
        hilbertEntry (s m) n + hilbertEntry m (s n) := by
    have hs (x : TreeN) : p (s x) = !(p x) := rfl
    unfold ffHistoryRawEntry hilbertEntry
    rw [TreeN.succ_add,TreeN.add_succ,hs,hs]
    cases p m <;> cases p n <;>
        simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,
            ite_true,ite_false,add_add_add_comm,add_neg_cancel,neg_add_cancel,add_zero]

theorem top (n : TreeN) : r o n = hilbertEntry o n + hilbertEntry o (s (s n)) := by
    have hh : p (s (s n)) = p n := Bool.not_not _
    unfold ffHistoryRawEntry hilbertEntry
    rw [TreeN.zero_add,hh]
    have h : (natCast o:QStar) = 𝟘 := rfl
    have hp : p o = false := rfl
    rw [hp,h,zero_add,zero_add,inv_negative,inv_negative]
    cases p n <;> simp only [Bool.false_eq_true,ite_true,ite_false,add_zero]

def before (m : TreeN) : TreeN → QStar
    | [] => 𝟘
    | _::n => r m n

theorem commute (m n : TreeN) :
        before m n + -before n m = r (s m) n + r m (s n) := by
    cases m with
    | nil =>
        cases n with
        | nil =>
            change (𝟘:QStar) + -𝟘 = r (s o) o + r o (s o)
            rw [skew o,neg_add_cancel,neg_zero,add_zero]
        | cons j n =>
            cases j
            change r o n + -(𝟘:QStar) = r (s o) (s n) + r o (s (s n))
            rw [next_sum,shift_both,neg_zero,add_zero,top]
    | cons i m =>
        cases i
        cases n with
        | nil =>
            change 𝟘 + -r o m = r (s (s m)) o + r (s m) (s o)
            rw [zero_add,skew o (s (s m)),skew (s o) (s m),← neg_add,
                add_comm (r o (s (s m))),next_sum,shift_both,top]
        | cons j n =>
            cases j
            change r (s m) n + -r (s n) m = r (s (s m)) (s n) + r (s m) (s (s n))
            rw [skew m (s n),neg_neg,next_sum,next_sum,shift_both (s m) n,shift_both m (s n)]

def energyEntry (m n : TreeN) : QStar := before m n + -r m (s n)

theorem energy_symmetric (m n : TreeN) : energyEntry m n = energyEntry n m := by
    have h := commute m n
    rw [skew n (s m)] at h
    unfold energyEntry
    have hh := congrArg (fun x => x + (before n m + -r m (s n))) h
    rw [add_assoc, ← add_assoc (-before n m),neg_add_cancel,zero_add,
        add_add_add_comm (-r n (s m)),add_neg_cancel,add_zero,add_comm (-r n (s m))] at hh
    exact hh

def rowSum (m : TreeN) : TreeN → QStar
    | [] => 𝟘
    | _::n => rowSum m n + energyEntry m n

theorem row_telescope (m N : TreeN) : rowSum m N = r m o + -before m N + -r m N := by
    induction N with
    | nil =>
        change (𝟘:QStar) = r m o + -𝟘 + -r m o
        rw [neg_zero,add_zero,add_neg_cancel]
    | cons i n ih =>
        cases i
        change rowSum m n + (before m n + -r m (s n)) = r m o + -r m n + -r m (s n)
        rw [ih,add_right_comm (r m o),add_assoc,← add_assoc (-before m n),neg_add_cancel,zero_add]

end CNNA.WordPolar
