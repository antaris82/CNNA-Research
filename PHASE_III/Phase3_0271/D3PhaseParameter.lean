import Phase3_0271.D3ContactCross

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperECarry CNNA.PaperELagCoding
open CNNA.PaperELag CNNA.PaperEAngle CNNA.PaperEWaiting.DoseProfile
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.PhaseParameter

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half

private theorem half_sum (x : F) : H*(x+x)=x := by rw [left_distrib, ← right_distrib, c109_half_double,one_mul]

theorem negative_half (k : TreeN) (h : ¬ 𝟘 < Y k) : D k = H*A (qconst (C k)) := by
  have hcarry : carry k k=false := Bool.eq_false_iff.mpr (fun e => h ((carry_double k).mp e))
  have e := d_twice k
  rw [hcarry,bit_zero,add_zero] at e
  have q := congrArg (fun a : F => H*a) e
  rw [half_sum,show D (k+k)=A (oriented (k+k)) from rfl,orient_neg h] at q
  exact q

theorem positive_half (k : TreeN) (h : 𝟘 < Y k) : D k = 𝟙 + -(H*A (qconst (C k))) := by
  have he := d_twice k
  rw [(carry_double k).mpr h,bit_one,show D (k+k)=A (oriented (k+k)) from rfl,orient_pos h,CNNA.PaperEAngle.opposite] at he
  have q := congrArg (fun a : F => H*a) he
  rw [half_sum] at q
  change D k = H*(𝟙 + -A (qconst (C k)) + 𝟙) at q
  rw [left_distrib H (𝟙 + -A (qconst (C k))) 𝟙,left_distrib,mul_one,mul_neg,add_right_comm,c109_half_double] at q
  exact q

theorem negative_range (k : TreeN) (h : ¬ 𝟘 < Y k) : D k ≤ H := by
  rw [negative_half k h]
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (CNNA.PaperEAngle.range (qconst (C k))).2
  rwa [mul_one] at h

theorem positive_range (k : TreeN) (h : 𝟘 < Y k) : H ≤ D k := by
  rw [positive_half k h]
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (CNNA.PaperEAngle.range (qconst (C k))).2
  rw [mul_one] at h
  have ht := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg h)
  have e : (𝟙:F)+ -H=H := by
    calc
      (𝟙:F)+ -H=(H+H)+ -H := congrArg (fun a : F => a+ -H) c109_half_double.symm
      _=H := by rw [add_assoc,add_neg_cancel,add_zero]
  rwa [e] at ht

theorem close_negative_turn (k : TreeN) {r : Q}
    (hd : D k < H*A (qconst r)) : ¬ 𝟘 < Y k ∧ r < C k := by
  have hx : H*A (qconst r) ≤ H := by
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (CNNA.PaperEAngle.range (qconst r)).2
    rwa [mul_one] at h
  have hn : ¬ 𝟘 < Y k := fun h => TreeR.not_lt_of_le (TreeR.le_trans hx (positive_range k h)) hd
  refine ⟨hn,?_⟩
  rcases TOField.lt_or_le r (C k) with t|t
  · exact t
  · have he := CNNA.PaperEAngle.antitone (qconst (C k)) (qconst r) (by rw [eval_const,eval_const]; exact ofQ_le_ofQ t)
    have hp := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) he
    rw [← negative_half k hn] at hp
    exact False.elim (TreeR.not_lt_of_le hp hd)

theorem close_positive_turn (k : TreeN) {r : Q}
    (hd : 𝟙 + -(H*A (qconst r)) < D k) : 𝟘 < Y k ∧ r < C k := by
  have hx : H*A (qconst r) ≤ H := by
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (CNNA.PaperEAngle.range (qconst r)).2
    rwa [mul_one] at h
  have hm := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg hx)
  have e : (𝟙:F)+ -H=H := by
    calc
      (𝟙:F)+ -H=(H+H)+ -H := congrArg (fun a : F => a+ -H) c109_half_double.symm
      _=H := by rw [add_assoc,add_neg_cancel,add_zero]
  rw [e] at hm
  rcases TOField.lt_or_le 𝟘 (Y k) with h|h
  · refine ⟨h,?_⟩
    rcases TOField.lt_or_le r (C k) with t|t
    · exact t
    · have u := CNNA.PaperEAngle.antitone (qconst (C k)) (qconst r) (by rw [eval_const,eval_const]; exact ofQ_le_ofQ t)
      have v := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) u
      have w := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg v)
      rw [← positive_half k h] at w
      exact False.elim (TreeR.not_lt_of_le w hd)
  · have hn : ¬ 𝟘 < Y k := fun t => TOField.not_lt_of_le h t
    exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans (negative_range k hn) hm) hd)

end CNNA.PaperEWaiting.PhaseParameter
