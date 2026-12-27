import Phase3_0271.LagCoding
import Phase3_0271.LagCarry

/-!
A low cut is the difference of two final segments in turn coordinates.  Everything
on the Boolean side is computed by the native orbit.  Turn coordinates enter only
in the two sector theorems below; the hypotheses display the exact compatibility
with the port signs, the folded distance to the horizontal and its threshold.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge
open CNNA.PaperEPrototype CNNA.PaperECalibration CNNA.PaperECarry

namespace CNNA.PaperELagCoding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half

private theorem first_pos : 𝟘 < ordinate u := by
  change 𝟘 < quarterQ*𝟙 + phaseC*𝟘
  rw [mul_one,mul_zero,add_zero]
  exact quarter_pos

theorem cut_carry (i : TreeN) : cut i = carry i u := by
  have hh : cut i = true ↔ carry i u = true := by
    rw [cut_iff,carry_add,TreeN.add_one,mul_right_comm]
    constructor
    · intro he
      rw [mul_comm _ (ordinate u)]
      exact TOField.mul_pos first_pos he
    · intro he
      rcases TOField.lt_or_le 𝟘 (ordinate i*ordinate (s i)) with ht|ht
      · exact ht
      have he' := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt first_pos) ht
      rw [zero_mul] at he'
      exact False.elim (TOField.not_lt_of_le he' he)
  cases ht : cut i with
  | false => exact (Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp ht (hh.mpr h))).symm
  | true => exact (hh.mp ht).symm

private theorem doubled_sign (i : TreeN) (hc : cut i = false) :
    (carry i (s i) = false → 𝟘 < ordinate (i+s i)) ∧
    (carry i (s i) = true → ordinate (i+s i) < 𝟘) := by
  have hz : ordinate (i+s i) ≠ 𝟘 := by
    rw [TreeN.add_succ]
    exact second_ne apparatus.out _
  have hn : ordinate i*ordinate (s i) ≤ 𝟘 :=
    TOField.le_of_not_lt (fun h => Bool.eq_false_iff.mp hc ((cut_iff _).mpr h))
  constructor
  · intro hm
    apply TOField.lt_of_le_of_ne _ (Ne.symm hz)
    rcases TOField.le_or_lt 𝟘 (ordinate (i+s i)) with he|he
    · exact he
    have hg : ordinate i*ordinate (s i) ≠ 𝟘 := by
      cases i with
      | nil =>
        have hx : 𝟘 < ordinate (o+s o) := first_pos
        exact False.elim (TOField.lt_irrefl _ (TOField.lt_trans he hx))
      | cons d k =>
        cases d
        exact TField.mul_ne_zero' (second_ne apparatus.out k) (second_ne apparatus.out (s k))
    have ha := TOField.neg_lt_neg (TOField.lt_of_le_of_ne hn hg)
    have hb := TOField.neg_lt_neg he
    rw [neg_zero] at ha hb
    have hm' := TOField.mul_pos ha hb
    rw [neg_mul,mul_neg,neg_neg] at hm'
    exact False.elim (Bool.eq_false_iff.mp hm ((carry_add _ _).mpr hm'))
  · intro hm
    intro ht
    have hh := TOField.mul_le_mul_of_nonneg_right ht hn
    rw [zero_mul] at hh
    exact TOField.not_lt_of_le hh ((carry_add _ _).mp hm)

def lower (i : TreeN) := cut i || carry i (s i) || dip i
def upper (i : TreeN) := cut i || (carry i (s i) && !dip i)

theorem dip_masks (i : TreeN) : bit (dip i) = bit (lower i) + -bit (upper i) := by
  unfold lower upper
  cases hc : cut i with
  | true =>
    rw [cut_dip i hc]
    exact (add_neg_cancel _).symm
  | false =>
    cases carry i (s i) <;> cases dip i <;>
      simp only [Bool.false_or,Bool.true_or,Bool.not_false,Bool.not_true,
        Bool.false_and,Bool.true_and,bit_zero,bit_one,neg_zero,add_zero,add_neg_cancel]

private theorem half_sum (x p a : F) :
    x + H*(𝟙+p+a) = H*(𝟙+(x+(x+p)+a)) := by
  rw [← add_assoc x x,← add_assoc 𝟙 (x+x+p),← add_assoc 𝟙 (x+x),
    add_comm 𝟙 (x+x),add_assoc (x+x),add_assoc (x+x),left_distrib H (x+x),half_cancel]

private theorem low_half {x p a : F} (h : x+(x+p) ≤ 𝟙+ -a) :
    x + H*(𝟙+p+a) ≤ 𝟙 := by
  have he := TreeR.add_le_add_right a h
  rw [add_assoc 𝟙,neg_add_cancel,add_zero] at he
  rw [half_sum]
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
    (TreeR.add_le_add_left 𝟙 he)
  rwa [half_cancel] at hh

private theorem high_half {x p a : F} (h : 𝟙+ -a ≤ x+(x+p)) :
    𝟙 ≤ x + H*(𝟙+p+a) := by
  have he := TreeR.add_le_add_right a h
  rw [add_assoc 𝟙,neg_add_cancel,add_zero] at he
  rw [half_sum]
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
    (TreeR.add_le_add_left 𝟙 he)
  rwa [half_cancel] at hh

private theorem reverse_gap {x y : F} (h : x ≤ 𝟙 + -y) : y ≤ 𝟙 + -x := by
  have he := TreeR.add_le_add_right y h
  rw [add_assoc 𝟙,neg_add_cancel,add_zero,add_comm x] at he
  have hh := TreeR.add_le_add_right (-x) he
  rwa [add_assoc,add_neg_cancel,add_zero] at hh

private theorem reverse_gap' {x y : F} (h : 𝟙 + -y ≤ x) : 𝟙 + -x ≤ y := by
  have he := TreeR.add_le_add_right y h
  rw [add_assoc 𝟙,neg_add_cancel,add_zero,add_comm x] at he
  have hh := TreeR.add_le_add_right (-x) he
  rwa [add_assoc y,add_neg_cancel,add_zero] at hh

private theorem sectors (D g : TreeN → F) (b : F)
    (hpb : D u+b < 𝟙) (hb : 𝟘 < b)
    (hadd : ∀ i j, D i+D j=D (i+j)+bit (carry i j))
    (bd : ∀ i, 𝟘 ≤ D i ∧ D i ≤ 𝟙)
    (hg : ∀ i, (𝟘 < ordinate (i+s i) → g i = 𝟙 + -D (i+s i)) ∧
      (ordinate (i+s i) < 𝟘 → g i = D (i+s i)))
    (htest : ∀ i, (dip i=true → g i ≤ b) ∧ (dip i=false → b ≤ g i)) (i : TreeN) :
    ((bit (lower i) = 𝟘 ∧ D i+H*(𝟙 + D u + b) ≤ 𝟙) ∨
      (bit (lower i)=𝟙 ∧ 𝟙 ≤ D i+H*(𝟙 + D u + b))) ∧
    ((bit (upper i) = 𝟘 ∧ D i+H*(𝟙 + D u + -b) ≤ 𝟙) ∨
      (bit (upper i)=𝟙 ∧ 𝟙 ≤ D i+H*(𝟙 + D u + -b))) := by
  have he := hadd i u
  rw [TreeN.add_one,← cut_carry] at he
  have hp := TreeR.le_of_lt hb
  have hn := negative hp
  rw [neg_zero] at hn
  have h₀ := TreeR.add_le_add_left 𝟙 hn
  have h₁ := TreeR.add_le_add_left 𝟙 hp
  rw [add_zero] at h₀ h₁
  unfold lower upper
  cases hc : cut i with
  | true =>
    rw [hc,bit_one] at he
    have hx := TreeR.add_le_add_right 𝟙 (bd (s i)).1
    rw [zero_add,← he] at hx
    have hy := TreeR.lt_of_lt_of_le hpb hx
    rw [add_comm (D u)] at hy
    have hh := TreeR.add_le_add_right (-D u) (TreeR.le_of_lt hy)
    rw [add_assoc b,add_assoc (D i),add_neg_cancel,add_zero,add_zero] at hh
    have ht := TreeR.add_le_add hh hx
    rw [add_comm b] at ht
    exact ⟨Or.inr ⟨rfl,high_half (TreeR.le_trans h₀ (TreeR.le_trans h₁ ht))⟩,
      Or.inr ⟨rfl,high_half (by rw [neg_neg]; exact ht)⟩⟩
  | false =>
    rw [hc,bit_zero,add_zero] at he
    have hh : D i + (D i + D u) = D (i+s i)+bit (carry i (s i)) := by
      rw [he,hadd]
    cases hm : carry i (s i) with
    | false =>
      rw [hm,bit_zero,add_zero] at hh
      have hz := (hg i).1 ((doubled_sign _ hc).1 hm)
      have ht := TreeR.le_trans (bd (i+s i)).2 h₁
      refine ⟨?_,Or.inl ⟨rfl,low_half (by rw [hh,neg_neg]; exact ht)⟩⟩
      cases hd : dip i with
      | false =>
        have hu := (htest i).2 hd
        rw [hz] at hu
        exact Or.inl ⟨rfl,low_half (by rw [hh]; exact reverse_gap hu)⟩
      | true =>
        have hu := (htest i).1 hd
        rw [hz] at hu
        exact Or.inr ⟨rfl,high_half (by rw [hh]; exact reverse_gap' hu)⟩
    | true =>
      rw [hm,bit_one,add_comm (D (i+s i))] at hh
      have hz := (hg i).2 ((doubled_sign _ hc).2 hm)
      have ht := TreeR.add_le_add_left 𝟙 (bd (i+s i)).1
      rw [add_zero] at ht
      refine ⟨Or.inr ⟨rfl,high_half (by rw [hh]; exact TreeR.le_trans h₀ ht)⟩,?_⟩
      cases hd : dip i with
      | false =>
        have hu := (htest i).2 hd
        rw [hz] at hu
        exact Or.inr ⟨rfl,high_half (by rw [hh,neg_neg]; exact TreeR.add_le_add_left 𝟙 hu)⟩
      | true =>
        have hu := (htest i).1 hd
        rw [hz] at hu
        exact Or.inl ⟨rfl,low_half (by rw [hh,neg_neg]; exact TreeR.add_le_add_left 𝟙 hu)⟩

theorem sector_low (D g : TreeN → F) (b : F)
    (_hp : 𝟘 < D u) (hpb : D u+b < 𝟙) (hb : 𝟘 < b)
    (hadd : ∀ i j, D i+D j=D (i+j)+bit (carry i j))
    (bd : ∀ i, 𝟘 ≤ D i ∧ D i ≤ 𝟙)
    (hg : ∀ i, (𝟘 < ordinate (i+s i) → g i = 𝟙 + -D (i+s i)) ∧
      (ordinate (i+s i) < 𝟘 → g i = D (i+s i)))
    (htest : ∀ i, (dip i=true → g i ≤ b) ∧ (dip i=false → b ≤ g i)) (i : TreeN) :
    (bit (lower i) = 𝟘 ∧ D i+H*(𝟙 + D u + b) ≤ 𝟙) ∨
    (bit (lower i)=𝟙 ∧ 𝟙 ≤ D i+H*(𝟙 + D u + b)) :=
  (sectors D g b hpb hb hadd bd hg htest i).1

theorem sector_high (D g : TreeN → F) (b : F)
    (_hp : 𝟘 < D u) (hpb : D u+b < 𝟙) (hb : 𝟘 < b)
    (hadd : ∀ i j, D i+D j=D (i+j)+bit (carry i j))
    (bd : ∀ i, 𝟘 ≤ D i ∧ D i ≤ 𝟙)
    (hg : ∀ i, (𝟘 < ordinate (i+s i) → g i = 𝟙 + -D (i+s i)) ∧
      (ordinate (i+s i) < 𝟘 → g i = D (i+s i)))
    (htest : ∀ i, (dip i=true → g i ≤ b) ∧ (dip i=false → b ≤ g i)) (i : TreeN) :
    (bit (upper i) = 𝟘 ∧ D i+H*(𝟙 + D u + -b) ≤ 𝟙) ∨
    (bit (upper i)=𝟙 ∧ 𝟙 ≤ D i+H*(𝟙 + D u + -b)) :=
  (sectors D g b hpb hb hadd bd hg htest i).2

end CNNA.PaperELagCoding
