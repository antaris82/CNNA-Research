import Phase3_0271.LagOrient
import Phase3_0271.LagAdd

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype.ReturnStep
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperECarry CNNA.PaperEAngle
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)

set_option maxHeartbeats 600000
local notation "a" => abscissa
local notation "b" => ordinate

private theorem scale_pos {x y : QStar} (h : 𝟘 < y) : 𝟘 < x*y ↔ 𝟘 < x := by
  constructor
  · intro hx
    rcases TOField.lt_or_le 𝟘 x with t|t
    · exact t
    · have r := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt h) t
      rw [zero_mul] at r
      exact False.elim (TOField.not_lt_of_le r hx)
  · exact fun t => TOField.mul_pos t h

private theorem qneg_pos (x : QStar) : 𝟘 < -x ↔ x < 𝟘 := by
  constructor
  · intro h
    have q := TOField.add_lt_add_right x h
    rwa [neg_add_cancel,zero_add] at q
  · intro h
    have q := TOField.add_lt_add_right (-x) h
    rwa [add_neg_cancel,zero_add] at q

private theorem sign_cases (i : TreeN) :
    (carry i i = true → eval (oriented i) < 𝟘) ∧ (carry i i = false → 𝟘 ≤ eval (oriented i)) := by
  cases i with
  | nil =>
    change (carry o o = true → _) ∧ (carry o o = false → _)
    rw [(carry_zero o).1]
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    change 𝟘 ≤ eval (oriented o)
    rw [orient_neg (show ¬𝟘 < b o from TOField.lt_irrefl _),eval_const]
    change 𝟘 ≤ ofQ (𝟙 : QStar)
    rw [ofQ_one]
    exact TreeR.le_of_lt TreeR.zero_lt_one
  | cons d n =>
    cases d
    let i := s n
    have aux (q : QStar) (hq : eval (oriented i) = ofQ q)
        (hh : carry i i = true ↔ q < 𝟘) :
        (carry i i = true → eval (oriented i) < 𝟘) ∧ (carry i i = false → 𝟘 ≤ eval (oriented i)) := by
      rw [hq]
      constructor
      · intro t
        have h := ofQ_lt_ofQ (hh.mp t)
        rwa [ofQ_zero] at h
      · intro t
        have z := ofQ_le_ofQ (TOField.le_of_not_lt (fun r => Bool.eq_false_iff.mp t (hh.mpr r)))
        rwa [ofQ_zero] at z
    rcases TOField.lt_or_le 𝟘 (b i) with h|h
    · apply aux (-(a i))
      · rw [orient_pos h,eval_neg,eval_const,ofQ_neg]
      · rw [doubled_iff,scale_pos h,← qneg_pos,neg_neg]
    · have hc := (qneg_pos _).mpr (TOField.lt_of_le_of_ne h (second_ne apparatus.out n))
      apply aux (a i)
      · rw [orient_neg (TOField.not_lt_of_le h),eval_const]
      · rw [doubled_iff,← qneg_pos (a i),← scale_pos (x:= -a i) hc,neg_mul_neg]

theorem double_cos (i : TreeN) : A (T (oriented i)) = A (qconst (a (i+i))) := by
  apply cosine.same
  rw [eval_T,square_cos,eval_const]
  have h : (z i).1*(z i).1+(z i).2*(z i).2=𝟙 := phase_unit apparatus.out _
  change _ = (z (i+i)).1
  rw [orbit_add]
  change _ = (z i).1*(z i).1 + -((z i).2*(z i).2)
  rw [← h,neg_add,add_assoc,← add_assoc ((z i).1*(z i).1) (-((z i).1*(z i).1)),add_neg_cancel,zero_add]

theorem d_twice (i : TreeN) : D i+D i=D (i+i)+bit (carry i i) := by
  unfold D
  cases h : carry i i with
  | true =>
    rw [negative _ ((sign_cases i).1 h),orient_pos ((carry_double i).mp h),CNNA.PaperEAngle.opposite,
        double_cos,bit_one,add_add_add_comm,← neg_add,half_split,add_right_comm]
  | false =>
    have w : ¬ 𝟘 < b (i+i) := fun r => Bool.eq_false_iff.mp h ((carry_double i).mpr r)
    rw [positive _ ((sign_cases i).2 h),orient_neg w,double_cos,bit_zero,add_zero,half_split]

theorem d_range : Bdd D := fun _ => cosine.range _

theorem d_add (i j : TreeN) : D i+D j=D (i+j)+bit (carry i j) :=
  turn_add D d_range d_twice i j

def stride (k : TreeN) := D (s k+s k)

theorem aperiodic : Turns stride := by
  constructor
  · intro i
    rw [stride,TreeN.succ_add]
    exact d_pos _
  · intro i
    rw [stride,TreeN.succ_add]
    exact d_lt _
  · intro i j
    have sh (e f : TreeN) : (e+e)+(f+f)=(e+f)+(e+f) := by
      rw [TreeN.add_assoc,TreeN.add_left_comm e f,← TreeN.add_assoc]
    rw [stride,stride,stride,d_add,← TreeN.succ_add i (s j),← sh]
    cases carry (s i+s i) (s j+s j) with
    | false => rw [bit_zero,add_zero]; exact Or.inl rfl
    | true => rw [bit_one]; exact Or.inr rfl

end CNNA.PaperELag
