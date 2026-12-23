import Cert11Base

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELimit CNNA.PaperETemporal CNNA.PaperFNativeBinary CNNA.PaperEExact CNNA.PaperEAngle
namespace CNNA.PaperECert
local notation "F" => TreeR QStar
local notation "H" => c109Half

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Angular (d l h e i j : Signed) : Prop :=
  ∀ x : Quad, Bounds d l h (eval x) → Bounds e i j (A x)

theorem initial (d l h : Signed) : Angular d l h unit nil unit := by
  intro x _
  rw [Bounds,r_one,r_zero,one_mul]
  exact CNNA.PaperEAngle.range x

theorem halved {d l h e : Signed} {x : F} (q : Bounds d l h x)
    (w : (le (inc d d) e && le e (inc d d)) = true) :
    Bounds e l h (H*x) := by
  rw [Bounds,← r_eq w,r_add,← mul_assoc,right_distrib,← left_distrib,c109_half_double,mul_one]
  exact q

theorem step_up {d a b e i j : Signed} (hd : 𝟘 < r d)
    (q : Angular d a b e i j)
    (l h f : Signed)
    (hl : le l nil = false)
    (c : (le (prod d a) (next d l) && le (next d h) (prod d b)) = true)
    (eq : (le (inc e e) f && le f (inc e e)) = true) :
    Angular d l h f i j := by
  intro x h'
  have r₁ := next_bounds hd h' hl c
  rw [← eval_T] at r₁
  rw [positive x (TreeR.le_of_lt (lower_sign hd h' hl))]
  exact halved (q _ r₁) eq

theorem step_down {d a b e i j : Signed} (hd : 𝟘 < r d)
    (q : Angular d a b e i j)
    (l h f u v : Signed)
    (hl : le (opp h) nil = false)
    (c : (le (prod d a) (next d (opp h)) && le (next d (opp l)) (prod d b)) = true)
    (eq : (le (inc e e) f && le f (inc e e)) = true)
    (w : (le u (inc f (opp j)) && le (inc f (opp i)) v) = true) :
    Angular d l h f u v := by
  intro x h'
  have r₁ := next_bounds hd (reverse h') hl c
  rw [neg_mul_neg,← eval_T] at r₁
  have hn := TreeR.add_lt_add_right (eval x) (lower_sign hd (reverse h') hl)
  rw [zero_add,neg_add_cancel] at hn
  rw [negative x hn]
  exact widened (sum_bounds (one_bounds f) (reverse (halved (q _ r₁) eq))) w

theorem angle_seed (d l h : Signed) (a b : Signed)
    (hx : (check l (prod a d, prod b d) &&
       check (opp h) (opp (prod a d),opp (prod b d))) = true) :
    Bounds d l h (eval (val a,val b)) := by
  rw [Bool.and_eq_true,check_ok,check_ok] at hx
  have he : real (prod a d,prod b d) = r d*eval (val a,val b) := by
    simp only [real,r,prod_ok]
    rw [mul_comm (val a),mul_comm (val b)]
    exact portion_eval (val d) (val a,val b)
  have hn : real (opp (prod a d),opp (prod b d)) = -real (prod a d,prod b d) := by
    simp only [real,opp_ok,eval,ofQ_neg,neg_mul,neg_add]
  rw [hn,he] at hx
  have hu := TreeR.neg_le_neg hx.2
  rw [opp_ok,ofQ_neg,neg_neg,neg_neg] at hu
  exact ⟨hx.1,hu⟩


theorem lifted_seed {d s l h : Signed} {x : Quad}
    (scale : (le s (prod d four) && le (prod d four) s) = true)
    (a b : Signed) (eq : val four*x.1=val a ∧ val four*x.2=val b)
    (hx : (check l (prod a d, prod b d) &&
       check (opp h) (opp (prod a d),opp (prod b d))) = true) :
    Bounds s l h (eval x) := by
  have t := angle_seed d l h a b hx
  have e : eval (val a, val b) = r four*eval x := by
    rw [← eq.1,← eq.2]
    exact portion_eval (val four) x
  rw [Bounds,r_eq scale,r_mul,mul_assoc,← e]
  exact t

theorem three_scaled : val four * threeQuarterQ = val three := by
  rw [threeQuarterQ,left_distrib,four_ok,three_ok]
  simp only [right_distrib,one_mul,quarter_double,half_double]
  rw [add_comm]

theorem phi_eq_seed :
    val four*(qconst threeQuarterQ).1=val three ∧ val four*(qconst threeQuarterQ).2=val nil := by
  exact ⟨three_scaled, (mul_zero _).trans nil_ok.symm⟩

theorem beta_eq_seed :
    val four*betaArg.1=val (opp three) ∧ val four*betaArg.2=val two := by
  simp only [betaArg,mul_neg,three_scaled,opp_ok]
  simp only [four_ok,two_ok,right_distrib,one_mul,half_double, and_self]

end CNNA.PaperECert
