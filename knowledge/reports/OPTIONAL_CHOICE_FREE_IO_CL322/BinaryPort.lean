import BinaryOrder
import Phase3_0270.Contacts

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
namespace CNNA.PaperEExact

local notation "Q" => QStar
local notation "F" => TreeR QStar

structure Rotor where
  x : Signed
  y : Signed
  h : Signed

def seed : Rotor := ⟨unit,nil,unit⟩
def turn (z : Rotor) : Rotor :=
  ⟨inc (opp (prod three z.x)) (opp (prod seven z.y)),
   inc z.x (opp (prod three z.y)), prod four z.h⟩

def Good (z : Rotor) (n : TreeN) : Prop :=
  𝟘 < val z.h ∧ val z.x = val z.h * (phaseOrbit n).1 ∧ val z.y = val z.h * (phaseOrbit n).2

theorem seed_good : Good seed TreeN.zero := by
  change 𝟘 < val unit ∧ val unit = val unit * 𝟙 ∧ val nil = val unit * 𝟘
  rw [nil_ok,unit_ok,mul_zero,mul_one]
  exact ⟨TOField.zero_lt_one,rfl,rfl⟩

theorem sum_pos {a b : Q} (ha : 𝟘 < a) (hb : 𝟘 < b) : 𝟘 < a+b := by
  have t := TOField.add_lt_add_left a hb
  rw [add_zero] at t
  exact TOField.lt_trans ha t

theorem two_pos : 𝟘 < val two := by
  rw [two_ok]
  exact sum_pos TOField.zero_lt_one TOField.zero_lt_one

theorem four_pos : 𝟘 < val four := by
  rw [four,inc_ok]
  exact sum_pos two_pos two_pos

private theorem fq : val four * quarterQ = 𝟙 := by
  simp only [four_ok,right_distrib,one_mul,quarter_double,half_double]

private theorem fc : val four * phaseC = -val three := by
  rw [phaseC,threeQuarterQ,mul_neg,left_distrib,fq,three_ok,add_comm]
  simp only [four_ok,right_distrib,one_mul,half_double]

theorem turn_good {z : Rotor} {n : TreeN} (g : Good z n) : Good (turn z) (TreeN.succ n) := by
  have orb : phaseOrbit (TreeN.succ n) = phaseStep (phaseOrbit n) := by
    rfl
  simp only [Good,orb,phaseStep,turn,prod_ok,opp_ok,inc_ok,seven_ok,g.2.1,g.2.2]
  refine ⟨TOField.mul_pos four_pos g.1,?_,?_⟩
  · rw [left_distrib,mul_neg,mul_mul_mul_comm (val four) (val z.h) phaseC,
        fc,neg_mul,mul_mul_mul_comm (val four) (val z.h) (quarterQ*r162SevenQ),
        ← mul_assoc (val four) quarterQ,fq,one_mul]
  · rw [left_distrib,mul_mul_mul_comm (val four) (val z.h) quarterQ,fq,one_mul,
        mul_mul_mul_comm (val four) (val z.h) phaseC,fc,neg_mul]

abbrev Pair := Signed × Signed
def real (r : Pair) : F := eval (val r.1,val r.2)
def sjoin (r v : Pair) : Pair := (inc r.1 v.1,inc r.2 v.2)
def scale (k : Signed) (r : Pair) : Pair := (prod k r.1,prod k r.2)
def sub (k : Signed) (r : Pair) : Pair := (inc r.1 (opp k),r.2)
def check (k : Signed) (r : Pair) : Bool := nzq (inc r.1 (opp k)) r.2

theorem sjoin_ok (r v : Pair) : real (sjoin r v) = real r + real v := by
  simp only [real,sjoin,inc_ok]
  exact eval_add (val r.1,val r.2) (val v.1,val v.2)

theorem scale_ok (k : Signed) (r : Pair) : real (scale k r) = ofQ (val k) * real r := by
  simp only [real,scale,prod_ok]
  exact portion_eval (val k) (val r.1,val r.2)

theorem sub_ok (k : Signed) (r : Pair) : real (sub k r) = real r + -ofQ (val k) := by
  simp only [real,sub,inc_ok,opp_ok,eval,ofQ_add,ofQ_neg]
  rw [add_right_comm]

theorem check_ok (k : Signed) (r : Pair) : check k r = true ↔ ofQ (val k) ≤ real r := by
  rw [check,nzq_ok]
  change 𝟘 ≤ real (sub k r) ↔ _
  rw [sub_ok, TreeR.le_def,neg_zero,add_zero, TreeR.le_def]

def den (z : Rotor) : Signed := prod two (prod z.h z.h)
def input (z : Rotor) (i : Bool) : Pair :=
  let v := prod two (prod z.x z.y)
  (prod z.h z.h, if i then opp v else v)

theorem den_pos {z : Rotor} {n : TreeN} (g : Good z n) : 𝟘 < val (den z) := by
  rw [den,prod_ok,prod_ok]
  exact TOField.mul_pos two_pos (TOField.mul_pos g.1 g.1)

theorem input_ok {z : Rotor} {n : TreeN} (g : Good z n) (i : Bool) :
    real (input z i) = ofQ (val (den z)) * eval (feed i n) := by
  rw [← portion_eval]
  have h : val (den z) * halfQ = val z.h * val z.h := by
    rw [den,prod_ok,prod_ok,mul_right_comm,two_ok,right_distrib,one_mul,half_double,one_mul]
  have t : val two * (val z.x * val z.y) =
      val (den z) * ((phaseOrbit n).1 * (phaseOrbit n).2) := by
    rw [g.2.1,g.2.2,mul_mul_mul_comm (val z.h) (phaseOrbit n).1,
        den,prod_ok,prod_ok,mul_assoc (val two)]
  rw [den,prod_ok,prod_ok] at h t
  cases i <;>
    simp only [real,input,feed,weight,counterWeight,portion,ite_true,Bool.false_eq_true,ite_false,
      opp_ok,prod_ok,den,
      h,t,mul_neg]

end CNNA.PaperEExact
