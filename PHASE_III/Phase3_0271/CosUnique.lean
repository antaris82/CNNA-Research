import Phase3_0271.CosAngle

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary
namespace CNNA.PaperEAngle

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Inside (x : Quad) := -𝟙 ≤ eval x ∧ eval x ≤ 𝟙

theorem beta_inside : Inside betaArg := by
  have hl := TreeR.neg_le_neg (TreeR.ofQ_le_ofQ (TOField.le_of_lt threeQuarter_lt_one))
  rw [ofQ_one] at hl
  have hn := TreeR.mul_pos c109_half_pos r162SqrtSevenReal_pos
  have hb := TreeR.add_le_add_left (-ofQ threeQuarterQ) (TreeR.le_of_lt hn)
  rw [add_zero] at hb
  have ht : r162SqrtSevenReal ≤ ofQ r162ThreeQ := by
    have hu : 𝟘 ≤ (𝟙:Q) := TOField.le_of_lt TOField.zero_lt_one
    have hu2 := TOField.add_le_add hu hu
    rw [zero_add] at hu2
    have hu3 := TOField.add_le_add hu2 hu
    rw [zero_add] at hu3
    apply r67C_le_of_sq_le _ _ (by rw [← ofQ_zero]; exact TreeR.ofQ_le_ofQ hu3)
    rw [r162SqrtSevenReal_square,← ofQ_mul]
    apply TreeR.ofQ_le_ofQ
    have hg := TOField.neg_le_neg hu2
    rw [neg_zero] at hg
    have h := TOField.add_le_add_left (r162ThreeQ*r162ThreeQ) hg
    rwa [add_zero] at h
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) ht
  rw [r162ThreeQ,ofQ_add,ofQ_add,ofQ_one,left_distrib,left_distrib,mul_one,c109_half_double] at hh
  have hq := TOField.add_le_add_right halfQ (TOField.le_of_lt quarter_pos)
  rw [zero_add] at hq
  have h3 : H ≤ ofQ threeQuarterQ := by rw [← halfR_agree]; exact TreeR.ofQ_le_ofQ hq
  have h4 := TreeR.add_le_add_left (-ofQ threeQuarterQ)
    (TreeR.le_trans hh (TreeR.add_le_add_left 𝟙 h3))
  rw [add_left_comm,neg_add_cancel,add_zero] at h4
  rw [Inside,beta_value]
  exact ⟨TreeR.le_trans hl hb,h4⟩

theorem inside_T (x : Quad) (h : Inside x) : Inside (T x) := by
  have sq : eval x*eval x ≤ 𝟙 := by
    cases decideNonneg x with
    | isTrue hx =>
      have hh := TreeR.mul_le_mul_of_nonneg_left hx h.2
      rw [mul_one] at hh
      exact TreeR.le_trans hh h.2
    | isFalse hx =>
      have hn := TreeR.neg_le_neg (TreeR.le_of_not_lt (fun e => hx (TreeR.le_of_lt e)))
      have hp := TreeR.neg_le_neg h.1
      rw [neg_zero] at hn
      rw [neg_neg] at hp
      have hh := TreeR.mul_le_mul_of_nonneg_left hn hp
      rw [mul_one,neg_mul_neg] at hh
      exact TreeR.le_trans hh hp
  have nn := omegaReal_square_nonneg (eval x)
  have hl := TreeR.add_le_add_right (-(𝟙:F)) (TreeR.add_le_add nn nn)
  have hr := TreeR.add_le_add_right (-(𝟙:F)) (TreeR.add_le_add sq sq)
  rw [zero_add,zero_add] at hl
  rw [add_assoc 𝟙 𝟙,add_neg_cancel,add_zero] at hr
  rw [Inside,eval_T]
  exact ⟨hl,hr⟩

structure Characterization (B : Quad → F) : Prop where
  range : ∀ x, Inside x → 𝟘 ≤ B x ∧ B x ≤ 𝟙
  left : ∀ x, Inside x → eval x < 𝟘 → B x = 𝟙 + -(H * B (T x))
  right : ∀ x, Inside x → 𝟘 ≤ eval x → B x = H * B (T x)

theorem canonical : Characterization A where
  range x _ := range x
  left x _ := negative x
  right x _ := positive x

private theorem scale_eps (n : TreeN) : H*ofQ (eps n) = ofQ (eps (s n)) := by
  rw [← halfR_agree,← ofQ_mul,← eps_succ_add n,left_distrib,← right_distrib,half_double,one_mul]

private theorem strict_negative (x : Quad) (h : ¬ 𝟘 ≤ eval x) : eval x < 𝟘 := by
  have hn := TreeR.neg_le_neg (TreeR.le_of_not_lt (fun e => h (TreeR.le_of_lt e)))
  rw [neg_zero,← eval_neg] at hn
  have hp := eval_strict_pos (qneg x) hn (by
    intro he
    have hh := congrArg Neg.neg he
    rw [eval_neg,neg_neg,neg_zero] at hh
    exact h (by rw [hh]; exact TreeR.le_refl _))
  rw [eval_neg] at hp
  have ht := TreeR.add_lt_add_right (eval x) hp
  rwa [zero_add,neg_add_cancel] at ht

private theorem reflect_le {x y e : F} (h : x ≤ y+e) :
    𝟙 + -y ≤ 𝟙 + -x + e := by
  have hh := TreeR.add_le_add_right e (TreeR.neg_le_neg h)
  rw [neg_add,add_assoc,neg_add_cancel,add_zero] at hh
  rw [add_assoc]
  exact TreeR.add_le_add_left _ hh

theorem contraction (n : TreeN) (B C : Quad → F)
    (b : Characterization B) (c : Characterization C) (x : Quad) (hx : Inside x) :
    B x ≤ C x + ofQ (eps n) := by
  induction n generalizing B C x with
  | nil =>
    change B x ≤ C x + ofQ (eps o)
    rw [eps_zero,ofQ_one]
    have h := TreeR.add_le_add_right 𝟙 (c.range x hx).1
    rw [zero_add] at h
    exact TreeR.le_trans (b.range x hx).2 h
  | cons a n ih =>
    cases a
    change B x ≤ C x + ofQ (eps (s n))
    cases decideNonneg x with
    | isTrue h =>
      have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
        (ih B C b c _ (inside_T x hx))
      rw [left_distrib,scale_eps] at t
      rw [b.right x hx h,c.right x hx h]
      exact t
    | isFalse h =>
      have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
        (ih C B c b _ (inside_T x hx))
      rw [left_distrib,scale_eps] at t
      rw [b.left x hx (strict_negative x h),c.left x hx (strict_negative x h)]
      exact reflect_le t

theorem unique (B : Quad → F) (b : Characterization B) (x : Quad) (h : Inside x) :
    B x = A x :=
  TreeR.le_antisymm
    (TreeR.le_of_forall_le_add_eps fun n => contraction n B A b canonical x h)
    (TreeR.le_of_forall_le_add_eps fun n => contraction n A B canonical b x h)

theorem unique_beta (B : Quad → F) (b : Characterization B) : B betaArg = beta :=
  unique B b betaArg beta_inside

end CNNA.PaperEAngle
