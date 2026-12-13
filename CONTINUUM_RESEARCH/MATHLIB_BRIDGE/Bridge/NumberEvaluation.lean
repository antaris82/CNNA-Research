import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TreeAnalysis.Instances

namespace CNNAComparison

open CSR CRing

noncomputable section

def count : TreeN → ℕ
  | [] => 0
  | _ :: xs => count xs + 1

def path : ℕ → TreeN
  | 0 => TreeN.zero
  | n+1 => TreeN.succ (path n)

theorem count_path (n : ℕ) : count (path n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => change count (path n) + 1 = n + 1; rw [ih]

theorem path_count (n : TreeN) : path (count n) = n := by
  induction n with
  | nil => rfl
  | cons c n ih => cases c; change TreeN.succ (path (count n)) = TreeN.succ n; rw [ih]

theorem count_add (a b : TreeN) : count (a+b) = count a + count b := by
  induction a with
  | nil => simp only [TreeN.nil_add,count,Nat.zero_add]
  | cons c a ih => rw [TreeN.cons_add]; change count (a+b)+1 = count a+1+count b; rw [ih]; omega

theorem count_mul (a b : TreeN) : count (a*b) = count a * count b := by
  induction a with
  | nil => rw [TreeN.nil_mul]; change 0 = 0 * count b; rw [Nat.zero_mul]
  | cons c a ih => rw [TreeN.cons_mul, count_add, ih]; change count b + count a * count b = (count a+1)*count b; ring

theorem count_le (a b : TreeN) : TreeN.PathLE a b ↔ count a ≤ count b := by
  constructor
  · intro h
    induction h with
    | zero_le n => exact Nat.zero_le _
    | succ_le c d h ih => exact Nat.succ_le_succ ih
  · induction a generalizing b with
    | nil => intro _; exact TreeN.PathLE.zero_le _
    | cons c a ih =>
      cases b with
      | nil => intro h; change count a+1 ≤ 0 at h; omega
      | cons d b => intro h; apply TreeN.PathLE.succ_le; apply ih; change count a+1 ≤ count b+1 at h; omega

private theorem count_zero : count TreeN.zero = 0 := rfl
private theorem count_one : count TreeN.one = 1 := rfl

def integerValue (z : TreeZ) : ℝ := (count z.pos : ℝ) - (count z.neg : ℝ)

theorem integer_mk (a b : TreeN) : integerValue (TreeZ.mkZ a b) = (count a : ℝ) - (count b : ℝ) := by
  have h := TreeZ.mkZ_pairEq a b
  unfold TreeN.PairEq at h
  have h' := congrArg count h
  rw [count_add,count_add] at h'
  unfold integerValue
  have hr : (count (TreeZ.mkZ a b).pos : ℝ) + count b = (count a : ℝ) + count (TreeZ.mkZ a b).neg := by exact_mod_cast h'
  linarith

theorem integer_ofN (a : TreeN) : integerValue (TreeZ.ofN a) = (count a : ℝ) := by
  rw [TreeZ.ofN,integer_mk,count_zero]; norm_num

theorem integer_add (a b : TreeZ) : integerValue (a+b) = integerValue a + integerValue b := by
  induction a using TreeZ.ind_mk with
  | h m n =>
    induction b using TreeZ.ind_mk with
    | h c d => rw [TreeZ.add_mk,integer_mk,integer_mk,integer_mk,count_add,count_add]; push_cast; ring

theorem integer_neg (a : TreeZ) : integerValue (-a) = -integerValue a := by
  induction a using TreeZ.ind_mk with
  | h a b => rw [TreeZ.neg_mk,integer_mk,integer_mk]; ring

theorem integer_mul (a b : TreeZ) : integerValue (a*b) = integerValue a * integerValue b := by
  induction a using TreeZ.ind_mk with
  | h m n =>
    induction b using TreeZ.ind_mk with
    | h c d => rw [TreeZ.mul_mk,integer_mk,integer_mk,integer_mk,count_add,count_add,count_mul,count_mul,count_mul,count_mul]; push_cast; ring

theorem integer_injective : Function.Injective integerValue := by
  intro a b h
  unfold integerValue at h
  have hs : count a.pos + count b.neg = count b.pos + count a.neg := by exact_mod_cast (show (count a.pos : ℝ) + count b.neg = count b.pos + count a.neg by linarith)
  have he : TreeN.PairEq a.pos a.neg b.pos b.neg := by
    unfold TreeN.PairEq
    have hh := congrArg path hs
    rw [← count_add,← count_add,path_count,path_count] at hh
    exact hh
  exact (TreeZ.mkZ_self a).symm.trans ((TreeZ.mkZ_sound he).trans (TreeZ.mkZ_self b))

theorem denominator_pos (f : Frac) : 0 < (count f.den : ℝ) := by
  cases h : f.den with
  | nil => have hp := f.pos; rw [h] at hp; cases hp
  | cons c n => change 0 < ((count n + 1 : ℕ) : ℝ); positivity

def fractionValue (f : Frac) : ℝ := integerValue f.num / count f.den

theorem fraction_equiv (f g : Frac) (h : Frac.Eqv f g) : fractionValue f = fractionValue g := by
  unfold Frac.Eqv at h
  have he := congrArg integerValue h
  rw [integer_mul,integer_mul,integer_ofN,integer_ofN] at he
  exact (div_eq_div_iff (ne_of_gt (denominator_pos f)) (ne_of_gt (denominator_pos g))).2 he

def rationalValue : QStar → ℝ :=
  Quot.lift (fun t => fractionValue (TriplePath.toFrac t)) (fun _ _ h => fraction_equiv _ _ h)

theorem rational_ofF (f : Frac) : rationalValue (TreeQ.ofF f) = fractionValue f := by
  change fractionValue (TriplePath.toFrac (TriplePath.ofFrac f)) = fractionValue f
  rw [TriplePath.toFrac_ofFrac]

theorem rational_injective : Function.Injective rationalValue := by
  intro a b h
  induction a using TreeQ.ind_ofF with
  | h f =>
    induction b using TreeQ.ind_ofF with
    | h g =>
      rw [rational_ofF,rational_ofF] at h
      have he := (div_eq_div_iff (ne_of_gt (denominator_pos f)) (ne_of_gt (denominator_pos g))).1 h
      apply TreeQ.ofF_sound
      apply integer_injective
      rw [integer_mul,integer_mul,integer_ofN,integer_ofN]
      exact he

theorem rational_add (a b : QStar) : rationalValue (a+b) = rationalValue a + rationalValue b := by
  induction a using TreeQ.ind_ofF with
  | h f =>
    induction b using TreeQ.ind_ofF with
    | h g =>
      rw [TreeQ.add_ofF,rational_ofF,rational_ofF,rational_ofF]
      unfold fractionValue
      change integerValue (f.num * g.dz + g.num * f.dz) / (count (f.den*g.den) : ℝ) = _
      rw [integer_add,integer_mul,integer_mul,integer_ofN,integer_ofN,count_mul]
      push_cast
      field_simp [ne_of_gt (denominator_pos f),ne_of_gt (denominator_pos g)]

theorem rational_mul (a b : QStar) : rationalValue (a*b) = rationalValue a * rationalValue b := by
  induction a using TreeQ.ind_ofF with
  | h f =>
    induction b using TreeQ.ind_ofF with
    | h g =>
      rw [TreeQ.mul_ofF,rational_ofF,rational_ofF,rational_ofF]
      unfold fractionValue
      change integerValue (f.num*g.num) / (count (f.den*g.den) : ℝ) = _
      rw [integer_mul,count_mul]; push_cast; exact (div_mul_div_comm _ _ _ _).symm

theorem rational_neg (a : QStar) : rationalValue (-a) = -rationalValue a := by
  induction a using TreeQ.ind_ofF with
  | h f => rw [TreeQ.neg_ofF,rational_ofF,rational_ofF]; change integerValue (-f.num) / (count f.den : ℝ) = _; rw [integer_neg]; unfold fractionValue; ring

theorem rational_zero : rationalValue (𝟘 : QStar) = 0 := by
  change rationalValue (TreeQ.ofF Frac.zero) = 0
  rw [rational_ofF]
  change integerValue (𝟘 : TreeZ) / (count TreeN.one : ℝ) = 0
  rw [← TreeZ.ofN_zero,integer_ofN,count_zero,count_one]
  norm_num

theorem rational_one : rationalValue (𝟙 : QStar) = 1 := by
  change rationalValue (TreeQ.ofF Frac.one) = 1
  rw [rational_ofF]
  change integerValue (𝟙 : TreeZ) / (count TreeN.one : ℝ) = 1
  rw [← TreeZ.ofN_one,integer_ofN,count_one]
  norm_num

theorem integer_nonneg (z : TreeZ) : TreeZ.NonNeg z ↔ 0 ≤ integerValue z := by
  constructor
  · intro h
    unfold TreeZ.NonNeg at h
    unfold integerValue
    rw [h,count_zero]; norm_num only [Nat.cast_zero,sub_zero]; exact Nat.cast_nonneg _
  · intro h
    unfold TreeZ.NonNeg
    rcases z.normal with hp | hn
    · unfold integerValue at h
      rw [hp,count_zero] at h
      norm_num only [Nat.cast_zero] at h
      have hc : count z.neg = 0 := by
        have hn : (0 : ℝ) ≤ count z.neg := by positivity
        exact_mod_cast (show (count z.neg : ℝ) = 0 by linarith)
      rw [← path_count z.neg,hc]; rfl
    · exact hn

theorem integer_le (a b : TreeZ) : TreeZ.LE a b ↔ integerValue a ≤ integerValue b := by
  unfold TreeZ.LE
  rw [integer_nonneg,integer_add,integer_neg]
  constructor <;> intro h <;> linarith

theorem rational_le (a b : QStar) : a ≤ b ↔ rationalValue a ≤ rationalValue b := by
  induction a using TreeQ.ind_ofF with
  | h f =>
    induction b using TreeQ.ind_ofF with
    | h g =>
      rw [rational_ofF,rational_ofF]
      have hh : Frac.LEF f g ↔ fractionValue f ≤ fractionValue g := by
        unfold Frac.LEF fractionValue
        rw [integer_le,integer_mul,integer_mul,integer_ofN,integer_ofN]
        exact (div_le_div_iff₀ (denominator_pos f) (denominator_pos g)).symm
      exact ⟨fun h => hh.mp (TreeQ.lef_of_le_ofF h),fun h => TreeQ.le_ofF_of_lef (hh.mpr h)⟩

theorem rational_lt (a b : QStar) : a < b ↔ rationalValue a < rationalValue b := by
  rw [TOField.lt_def,rational_le,not_le]

theorem rational_abs (a : QStar) : rationalValue (TOField.abs a) = |rationalValue a| := by
  rcases TOField.le_total (𝟘 : QStar) a with h | h
  · rw [TOField.abs_of_zero_le h,abs_of_nonneg]
    have he := (rational_le _ _).mp h
    rwa [rational_zero] at he
  · have hn : TOField.Nonneg (-a) := by
      change TOField.Nonneg ((𝟘 : QStar) + -a) at h
      rwa [CSR.zero_add] at h
    rw [TOField.abs_of_nonpos hn,rational_neg,abs_of_nonpos]
    have he := (rational_le _ _).mp h
    rwa [rational_zero] at he

end
end CNNAComparison
#print axioms CNNAComparison.integer_injective
#print axioms CNNAComparison.rational_injective
#print axioms CNNAComparison.rational_add
#print axioms CNNAComparison.rational_mul
#print axioms CNNAComparison.rational_le
