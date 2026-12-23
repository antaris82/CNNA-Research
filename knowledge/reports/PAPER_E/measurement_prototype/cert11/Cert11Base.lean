import LagLimits
import BinaryPort

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEExact CNNA.PaperEAngle
namespace CNNA.PaperECert
local notation "F" => TreeR QStar
local notation "H" => c109Half

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def r (i : Signed) : F := ofQ (val i)

theorem r_add (i j : Signed) : r (inc i j) = r i+r j := by
  simp only [r,inc_ok,ofQ_add]

theorem r_neg (i : Signed) : r (opp i) = -r i := by
  simp only [r,opp_ok,ofQ_neg]

theorem r_mul (i j : Signed) : r (prod i j) = r i*r j := by
  simp only [r,prod_ok,ofQ_mul]

theorem r_zero : r nil = 𝟘 := by rw [r,nil_ok,ofQ_zero]
theorem r_one : r unit = 𝟙 := by rw [r,unit_ok,ofQ_one]

theorem r_le {i j : Signed} (h : le i j = true) : r i ≤ r j :=
  ofQ_le_ofQ ((le_ok _ _).mp h)

theorem r_eq {i j : Signed} (h : (le i j && le j i) = true) : r i = r j := by
  rw [Bool.and_eq_true] at h
  exact TreeR.le_antisymm (r_le h.1) (r_le h.2)

theorem r_lt {i j : Signed} (h : le j i = false) : r i < r j := by
  have t : val i < val j := fun z => Bool.eq_false_iff.mp h ((le_ok _ _).mpr z)
  exact ofQ_lt_ofQ t

theorem r_pos {i : Signed} (h : le i nil = false) : 𝟘 < r i := by
  have t := r_lt h
  rwa [r_zero] at t

theorem cancel_lt {a b : F} {d : Signed} (hd : 𝟘 < r d) (h : r d*a < r d*b) : a < b := by
  rw [r,← ofQ_zero] at hd
  have p := TreeR.lt_of_ofQ_lt hd
  have q := ofQ_lt_ofQ (TOField.inv_pos p)
  rw [ofQ_zero] at q
  have z := TreeR.mul_lt_mul_of_pos_left q h
  rwa [r,← mul_assoc,← mul_assoc,← ofQ_mul, TField.inv_mul_cancel' (LocalStar.ne_zero_of_pos p),
    ofQ_one,one_mul,one_mul] at z

theorem cancel_le {a b d : F} (hd : 𝟘 < d) (h : d*a ≤ d*b) : a ≤ b := by
  exact TreeR.le_of_not_lt (fun q => TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left hd q))

def Bounds (d l h : Signed) (x : F) : Prop := r l ≤ r d*x ∧ r d*x ≤ r h

theorem widened {d l h a b : Signed} {x : F} (q : Bounds d l h x)
    (w : (le a l && le h b) = true) : Bounds d a b x := by
  rw [Bool.and_eq_true] at w
  exact ⟨TreeR.le_trans (r_le w.1) q.1, TreeR.le_trans q.2 (r_le w.2)⟩

theorem reverse {d l h : Signed} {x : F} (q : Bounds d l h x) :
    Bounds d (opp h) (opp l) (-x) := by
  rw [Bounds,r_neg,r_neg,mul_neg]
  exact ⟨TreeR.neg_le_neg q.2, TreeR.neg_le_neg q.1⟩

theorem sum_bounds {d l h a b : Signed} {x y : F} (q : Bounds d l h x) (t : Bounds d a b y) :
    Bounds d (inc l a) (inc h b) (x+y) := by
  rw [Bounds,r_add,r_add,left_distrib]
  exact ⟨TreeR.add_le_add q.1 t.1,TreeR.add_le_add q.2 t.2⟩

theorem one_bounds (d : Signed) : Bounds d d d 𝟙 := by
  rw [Bounds,mul_one]
  exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩

theorem bound_lt {d l h a b : Signed} {x y : F} (hd : 𝟘 < r d)
    (q : Bounds d l h x) (t : Bounds d a b y) (m : le a h = false) : x < y :=
  cancel_lt hd (TreeR.lt_of_le_of_lt q.2 (TreeR.lt_of_lt_of_le (r_lt m) t.1))

theorem lower_sign {d l h : Signed} {x : F} (hd : 𝟘 < r d)
    (q : Bounds d l h x) (hl : le l nil = false) : 𝟘 < x := by
  apply cancel_lt hd
  rw [mul_zero]
  exact TreeR.lt_of_lt_of_le (r_pos hl) q.1

theorem upper_sign {d l h : Signed} {x : F} (hd : 𝟘 < r d)
    (q : Bounds d l h x) (hh : le nil h = false) : x < 𝟘 := by
  apply cancel_lt hd
  rw [mul_zero]
  have v := r_lt hh
  rw [r_zero] at v
  exact TreeR.lt_of_le_of_lt q.2 v

def next (d i : Signed) := inc (inc (prod i i) (prod i i)) (opp (prod d d))

theorem r_next (d i : Signed) : r (next d i) = r i*r i+r i*r i+ -(r d*r d) := by
  rw [next,r_add,r_add,r_neg,r_mul,r_mul]

private theorem sqle {x y : F} (hx : 𝟘 ≤ x) (h : x ≤ y) : x*x ≤ y*y := by
  have z := TreeR.mul_le_mul_of_nonneg_left hx h
  rw [mul_comm x y] at z
  exact TreeR.le_trans z (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans hx h) h)

theorem next_bounds {d l h a b : Signed} {x : F} (hd : 𝟘 < r d)
    (q : Bounds d l h x) (hl : le l nil = false)
    (c : (le (prod d a) (next d l) && le (next d h) (prod d b)) = true) :
    Bounds d a b (x*x+x*x+ -𝟙) := by
  rw [Bool.and_eq_true] at c
  have s₁ := r_le c.1
  have s₂ := r_le c.2
  rw [r_mul,r_next] at s₁
  rw [r_mul,r_next] at s₂
  have pl := TreeR.le_of_lt (r_pos hl)
  have f := sqle pl q.1
  have g := sqle (TreeR.le_trans pl q.1) q.2
  have same : r d*(r d*(x*x+x*x+ -𝟙)) =
      (r d*x)*(r d*x)+(r d*x)*(r d*x)+ -(r d*r d) := by
    rw [← mul_assoc,left_distrib,left_distrib,mul_neg,mul_one,mul_mul_mul_comm (r d) (r d) x x]
  constructor
  · apply cancel_le hd
    rw [same]
    exact TreeR.le_trans s₁ (TreeR.add_le_add_right _ (TreeR.add_le_add f f))
  · apply cancel_le hd
    rw [same]
    exact TreeR.le_trans (TreeR.add_le_add_right _ (TreeR.add_le_add g g)) s₂

end CNNA.PaperECert
