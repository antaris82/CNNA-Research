import Phase3_0212.CL57Native
import Bridge.JointTorus.CL57Scalar
import Bridge.RealEvaluation
-- CL-57 (claim 4ed688b3197043bf9351a9c862617eab): accepted candidate file candidates/CL-57/7b53f9b9ff594f3290d4c84960377933/CL57Bridge.lean, body verbatim; integrated as comparison module Bridge.JointTorus.CL57Bridge.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless CNNAComparison

noncomputable section

namespace CL57

private theorem eval_nat (n : TreeN) :
    rationalValue (TField.natCast (K := QStar) n) = (count n : ℝ) := by
  induction n with
  | nil =>
    change rationalValue (𝟘 : QStar) = ((0 : ℕ) : ℝ)
    simpa only [Nat.cast_zero] using rational_zero
  | cons u n ih =>
    cases u
    change rationalValue ((𝟙 : QStar) + TField.natCast n) = ((count n+1 : ℕ) : ℝ)
    rw [rational_add,rational_one,ih,Nat.cast_add,Nat.cast_one,_root_.add_comm]

private theorem eval_inv_nat (n : TreeN) :
    rationalValue (inv (TField.natCast (K := QStar) (TreeN.succ n))) =
      ((count n : ℝ) + 1)⁻¹ := by
  have he := congrArg rationalValue (TField.inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) n))
  rw [rational_mul,rational_one,eval_nat] at he
  change _ * ((count n + 1 : ℕ) : ℝ) = 1 at he
  rw [Nat.cast_add,Nat.cast_one] at he
  rw [← one_div]
  exact (eq_div_iff (by positivity)).2 he

private theorem count1 : count UnaryPath.onePath = 1 := rfl
private theorem count2 : count UnaryPath.onePath.extend = 2 := rfl
private theorem count3 : count UnaryPath.onePath.extend.extend = 3 := rfl
private theorem count4 : count UnaryPath.onePath.extend.extend.extend = 4 := rfl

theorem exact_lambda (s : Bool) : realValue (l s) = lam s := by
  cases s <;>
    simp only [l,Bool.false_eq_true,ite_false,ite_true,real_ofQ,rational_add,rational_neg,
      rational_mul,r248CEnergy,r249M,three,four,r248Arity,eval_inv_nat,eval_nat,lam]
  all_goals norm_num [count1,count2,count3,count4]

theorem exact_cross (p : N) : realValue (B p (e p) (f p)) = -(1/2 : ℝ) := by
  rw [root_cross,real_ofQ,rational_neg,eval_inv_nat]
  norm_num [count1,three,TreeN.one]

def ip (p : N) (x y : H p) : ℝ := realValue (B p x y)

private theorem ip_comm (p : N) (x y : H p) : ip p x y = ip p y x := by
  exact congrArg realValue (omegaHaarCompletion_pair_comm p x y)

private theorem exact_two : realValue T = 2 := by
  change realValue ((𝟙 : F) + 𝟙) = 2
  rw [real_add,real_one,one_add_one_eq_two]

theorem base_energy (p : N) (s : Bool) :
    ip p (v p s) (v p s) = if s then 3 else 1 := by
  have hx := exact_cross p
  have hy : realValue (B p (f p) (e p)) = -(1/2 : ℝ) := by
    exact (congrArg realValue (omegaHaarCompletion_pair_comm p (f p) (e p))).trans hx
  cases s <;>
    simp only [ip,v,Bool.false_eq_true,ite_false,ite_true,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,real_add,real_neg,r249_eval_unit,real_one,hx,hy] <;> norm_num

theorem defect_energy (p : N) (s : Bool) :
    ip p (d p s) (d p s) = gval s * ip p (v p s) (v p s) := by
  simp only [ip,(existing_action p s).2.1,real_mul,real_add,real_neg,exact_lambda,gval,sub_eq_add_neg]

theorem within_plane_orthogonal (p : N) (s : Bool) : ip p (v p s) (d p s) = 0 := by
  rw [ip,(existing_action p s).1,real_zero]

theorem word_ip (p : N) (x y : H p) : ip p (word p x) (word p y) = ip p x y := by
  simp only [ip,word_preserves_pair]

theorem word_v_first (p : N) (s : Bool) (x : H p) :
    ip p (word p (v p s)) x = cv s*ip p (v p s) x + 2*ip p (d p s) x := by
  simp only [ip,(existing_action p s).2.2.1,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_scale_left,real_add,real_mul,real_neg,real_one,exact_two,exact_lambda,
    cv,sub_eq_add_neg]

theorem word_d_first (p : N) (s : Bool) (x : H p) :
    ip p (word p (d p s)) x = -(2*gval s)*ip p (v p s) x + cv s*ip p (d p s) x := by
  simp only [ip,(existing_action p s).2.2.2,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_scale_left,real_add,real_mul,real_neg,real_one,exact_two,exact_lambda,
    cv,gval,sub_eq_add_neg]

theorem word_v_second (p : N) (s : Bool) (x : H p) :
    ip p x (word p (v p s)) = cv s*ip p x (v p s) + 2*ip p x (d p s) := by
  rw [ip_comm p x,word_v_first,ip_comm p (v p s),ip_comm p (d p s)]

theorem word_d_second (p : N) (s : Bool) (x : H p) :
    ip p x (word p (d p s)) = -(2*gval s)*ip p x (v p s) + cv s*ip p x (d p s) := by
  rw [ip_comm p x,word_d_first,ip_comm p (v p s),ip_comm p (d p s)]

def written (p : N) (s : Bool) (x y : ℝ) : H p :=
  g p (S p (realInput x) (v p s)) (S p (realInput y) (d p s))

theorem written_read (p : N) (s : Bool) (x y : ℝ) (z : H p) :
    ip p (written p s x y) z = x*ip p (v p s) z + y*ip p (d p s) z := by
  simp only [written,ip,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    real_add,real_mul,realInput_spec]

theorem word_written (p : N) (s : Bool) (x y : ℝ) :
    word p (written p s x y) =
      written p s (cv s*x - 2*gval s*y) (2*x + cv s*y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_comm p z (word p (written p s x y)),
    omegaHaarCompletion_pair_comm p z (written p s _ _)]
  apply real_injective
  change ip p (word p (written p s x y)) z = ip p (written p s _ _) z
  rw [written_read]
  have hu : ip p (word p (written p s x y)) z =
      x*ip p (word p (v p s)) z + y*ip p (word p (d p s)) z := by
    simp only [written,word_add,word_scale,ip,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_scale_left,real_add,real_mul,realInput_spec]
  rw [hu,word_v_first,word_d_first]
  ring

theorem between_planes_orthogonal (p : N) :
    ip p (v p false) (v p true) = 0 ∧ ip p (v p false) (d p true) = 0 ∧
    ip p (d p false) (v p true) = 0 ∧ ip p (d p false) (d p true) = 0 := by
  have h00 := word_ip p (v p false) (v p true)
  have h01 := word_ip p (v p false) (d p true)
  have h10 := word_ip p (d p false) (v p true)
  have h11 := word_ip p (d p false) (d p true)
  simp only [word_v_first,word_d_first,word_v_second,word_d_second] at h00 h01 h10 h11
  apply mixed_fixed_zero <;> norm_num [cv,gval,lam] at h00 h01 h10 h11 ⊢ <;> linarith

theorem two_nondegenerate_planes (p : N) (s : Bool) :
    0 < ip p (v p s) (v p s) ∧ 0 < ip p (d p s) (d p s) := by
  have hpos : 0 < ip p (v p s) (v p s) := by rw [base_energy]; cases s <;> norm_num
  exact ⟨hpos,by rw [defect_energy]; exact mul_pos (gval_pos s) hpos⟩

end CL57
