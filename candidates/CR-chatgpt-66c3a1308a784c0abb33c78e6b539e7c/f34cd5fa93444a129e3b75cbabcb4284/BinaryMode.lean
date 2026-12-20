import TreeAnalysis.Instances
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResponseDynamics.Binary
open PolyId

local notation "R" => TreeR QStar

structure Triple (α : Type) where
    x : α
    y : α
    z : α

theorem triple_ext {v w : Triple R} (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
    cases v
    cases w
    cases hx
    cases hy
    cases hz
    rfl

section Expressions
variable {α : Type}

def map3 (f : α → α) (v : Triple α) : Triple α := ⟨f v.x, f v.y, f v.z⟩

variable [Add α]

def dbl (x : α) := x+x
def tri (x : α) := dbl x+x
def four (x : α) := dbl (dbl x)
def five (x : α) := four x+x
def eight (x : α) := dbl (four x)
def sixteen (x : α) := dbl (eight x)
def nine (x : α) := tri (tri x)
def thirtyNine (x : α) := tri (nine x+four x)

def pair [Mul α] (v w : Triple α) := tri (v.x*w.x) + v.y*w.y + v.z*w.z

variable [Neg α]

def first4 (v : Triple α) : Triple α :=
    ⟨v.x+v.y+dbl v.z, dbl v.y + -(dbl (tri v.x)), dbl v.z + -tri (v.x+v.y)⟩

def second4 (v : Triple α) : Triple α :=
    ⟨v.x+v.y+ -dbl v.z, dbl v.y + -(dbl (tri v.x)), dbl v.z+tri (v.x+v.y)⟩

def sweep16 (v : Triple α) : Triple α :=
    ⟨v.x+nine v.y+ -dbl v.z, -dbl (nine v.x+v.y+tri (dbl v.z)),
     -(tri (eight v.x + -v.x))+tri v.y+dbl (five v.z)⟩

def rot (v : Triple α) : Triple α :=
    ⟨tri v.y+v.z, -tri (tri v.x+v.z), tri (v.y + -v.x)⟩

def axis (x : α) : Triple α := ⟨x,x,-tri x⟩

def read (v : Triple α) := tri v.x + v.y + -tri v.z

def displacement (v : Triple α) : Triple α :=
    ⟨(sweep16 v).x + -sixteen v.x, (sweep16 v).y + -sixteen v.y,
      (sweep16 v).z + -sixteen v.z⟩
end Expressions

def origin : Triple R := ⟨𝟘,𝟘,𝟘⟩

private def p0 := TreeN.zero
private def p1 := TreeN.succ p0
private def p2 := TreeN.succ p1
private def p3 := TreeN.succ p2
private def p4 := TreeN.succ p3
private def p5 := TreeN.succ p4
private def u : Triple PE := ⟨PE.var p0, PE.var p1, PE.var p2⟩
private def w : Triple PE := ⟨PE.var p3, PE.var p4, PE.var p5⟩

private def val (a : Triple R) := lookup [a.x,a.y,a.z]
private def val2 (a b : Triple R) := lookup [a.x,a.y,a.z,b.x,b.y,b.z]

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem sweep_product (v : Triple R) : second4 (first4 v) = sweep16 v := by
    have hx : polyCheck (second4 (first4 u)).x (sweep16 u).x = true := by decide +kernel
    have hy : polyCheck (second4 (first4 u)).y (sweep16 u).y = true := by decide +kernel
    have hz : polyCheck (second4 (first4 u)).z (sweep16 u).z = true := by decide +kernel
    exact triple_ext (polyCheck_sound (val v) hx) (polyCheck_sound (val v) hy)
        (polyCheck_sound (val v) hz)

theorem skew (v t : Triple R) : pair (rot v) t = -pair v (rot t) := by
    have h : polyCheck (pair (rot u) w) (-pair u (rot w)) = true := by decide +kernel
    exact polyCheck_sound (val2 v t) h

theorem sweep_skew (v t : Triple R) :
    pair (sweep16 v) t + -pair v (sweep16 t) = five (pair (rot v) t) := by
    have h : polyCheck (pair (sweep16 u) w + -pair u (sweep16 w))
        (five (pair (rot u) w)) = true := by decide +kernel
    exact polyCheck_sound (val2 v t) h

theorem rot_axis (x : R) : rot (axis x) = origin := by
    have hx : polyCheck (rot (axis u.x)).x PE.zero = true := by decide +kernel
    have hy : polyCheck (rot (axis u.x)).y PE.zero = true := by decide +kernel
    have hz : polyCheck (rot (axis u.x)).z PE.zero = true := by decide +kernel
    exact triple_ext (polyCheck_sound (lookup [x]) hx) (polyCheck_sound (lookup [x]) hy)
        (polyCheck_sound (lookup [x]) hz)

theorem sweep_axis (x : R) : sweep16 (axis x) = map3 sixteen (axis x) := by
    have hx : polyCheck (sweep16 (axis u.x)).x (sixteen (axis u.x).x) = true := by decide +kernel
    have hy : polyCheck (sweep16 (axis u.x)).y (sixteen (axis u.x).y) = true := by decide +kernel
    have hz : polyCheck (sweep16 (axis u.x)).z (sixteen (axis u.x).z) = true := by decide +kernel
    exact triple_ext (polyCheck_sound (lookup [x]) hx) (polyCheck_sound (lookup [x]) hy)
        (polyCheck_sound (lookup [x]) hz)

theorem read_rot (v : Triple R) : read (rot v) = 𝟘 := by
    have h : polyCheck (read (rot u)) PE.zero = true := by decide +kernel
    exact polyCheck_sound (val v) h

theorem read_sweep (v : Triple R) : read (sweep16 v) = sixteen (read v) := by
    have h : polyCheck (read (sweep16 u)) (sixteen (read u)) = true := by decide +kernel
    exact polyCheck_sound (val v) h

theorem rot_square (v : Triple R) :
    rot (rot v) = ⟨tri (read v)+ -thirtyNine v.x, tri (read v)+ -thirtyNine v.y,
        -nine (read v) + -thirtyNine v.z⟩ := by
    have hx : polyCheck (rot (rot u)).x (tri (read u)+ -thirtyNine u.x) = true := by decide +kernel
    have hy : polyCheck (rot (rot u)).y (tri (read u)+ -thirtyNine u.y) = true := by decide +kernel
    have hz : polyCheck (rot (rot u)).z (-nine (read u) + -thirtyNine u.z) = true := by decide +kernel
    exact triple_ext (polyCheck_sound (val v) hx) (polyCheck_sound (val v) hy)
        (polyCheck_sound (val v) hz)

theorem oscillator (v : Triple R) (h : read v = 𝟘) :
    rot (rot v) = map3 (fun x => -thirtyNine x) v := by
    rw [rot_square, h]
    simp only [tri,dbl,nine,zero_add,neg_zero]
    rfl

theorem cubic (v : Triple R) :
    rot (rot (rot v)) = map3 (fun x => -thirtyNine x) (rot v) :=
    oscillator (rot v) (read_rot v)

section Direction
variable {α : Type} [Add α] [Neg α] [Mul α]

def directed4 (a b v : Triple α) : Triple α :=
    let wp := pair a v
    let zp := pair b v
    let cw := -wp+dbl zp
    let cz := -dbl zp + -wp
    ⟨four v.x + a.x*cw + b.x*cz,
     four v.y + a.y*cw + b.y*cz,
     four v.z + a.z*cw + b.z*cz⟩
end Direction

def w0 : Triple R := ⟨𝟙,𝟙,𝟘⟩
def z0 : Triple R := ⟨𝟘,𝟙,𝟙⟩
def w1 : Triple R := ⟨-𝟙,-𝟙,𝟘⟩
def z1 : Triple R := ⟨𝟘,-𝟙,𝟙⟩

theorem first_directed (v : Triple R) : directed4 w0 z0 v = first4 v := by
    let a : Triple PE := ⟨PE.one,PE.one,PE.zero⟩
    let b : Triple PE := ⟨PE.zero,PE.one,PE.one⟩
    have hx : polyCheck (directed4 a b u).x (first4 u).x = true := by decide +kernel
    have hy : polyCheck (directed4 a b u).y (first4 u).y = true := by decide +kernel
    have hz : polyCheck (directed4 a b u).z (first4 u).z = true := by decide +kernel
    exact triple_ext (polyCheck_sound (val v) hx) (polyCheck_sound (val v) hy)
        (polyCheck_sound (val v) hz)

theorem second_directed (v : Triple R) : directed4 w1 z1 v = second4 v := by
    let a : Triple PE := ⟨-PE.one,-PE.one,PE.zero⟩
    let b : Triple PE := ⟨PE.zero,-PE.one,PE.one⟩
    have hx : polyCheck (directed4 a b u).x (second4 u).x = true := by decide +kernel
    have hy : polyCheck (directed4 a b u).y (second4 u).y = true := by decide +kernel
    have hz : polyCheck (directed4 a b u).z (second4 u).z = true := by decide +kernel
    exact triple_ext (polyCheck_sound (val v) hx) (polyCheck_sound (val v) hy)
        (polyCheck_sound (val v) hz)

theorem ordered_word (v : Triple R) :
    directed4 w1 z1 (directed4 w0 z0 v) = sweep16 v := by
    rw [second_directed, first_directed, sweep_product]

theorem first_pair (v t : Triple R) :
    pair (first4 v) (first4 t) = sixteen (pair v t) := by
    have h : polyCheck (pair (first4 u) (first4 w)) (sixteen (pair u w)) = true := by decide +kernel
    exact polyCheck_sound (val2 v t) h

theorem second_pair (v t : Triple R) :
    pair (second4 v) (second4 t) = sixteen (pair v t) := by
    have h : polyCheck (pair (second4 u) (second4 w)) (sixteen (pair u w)) = true := by decide +kernel
    exact polyCheck_sound (val2 v t) h

theorem sweep_pair (v t : Triple R) :
    pair (sweep16 v) (sweep16 t) = sixteen (sixteen (pair v t)) := by
    rw [← sweep_product, ← sweep_product t, second_pair, first_pair]

private theorem zero_scalar (a : QStar) (ha : a ≠ 𝟘) (x : R) (h : ofQ a * x = 𝟘) : x = 𝟘 := by
    have hr := congrArg (fun z : R => ofQ (inv a) * z) h
    change ofQ (inv a) * (ofQ a * x) = ofQ (inv a) * 𝟘 at hr
    rw [← mul_assoc, ← ofQ_mul, TField.inv_mul_cancel' ha, ofQ_one, one_mul, mul_zero] at hr
    exact hr

private theorem dbl_zero (x : R) (h : dbl x = 𝟘) : x = 𝟘 := by
    have h2 : (𝟘 : QStar) < 𝟙+𝟙 := TOField.lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)
    apply zero_scalar _ (Ne.symm (TOField.ne_of_lt h2))
    rw [ofQ_add,ofQ_one,right_distrib,one_mul]
    exact h

private theorem tri_zero (x : R) (h : tri x = 𝟘) : x = 𝟘 := by
    have h2 : (𝟘 : QStar) < 𝟙+𝟙 := TOField.lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)
    have h3 := TOField.lt_trans h2 (lt_add_of_pos_right zero_lt_one)
    apply zero_scalar _ (Ne.symm (TOField.ne_of_lt h3))
    rw [ofQ_add,ofQ_add,ofQ_one,right_distrib,right_distrib,one_mul]
    exact h

theorem rot_zero_iff (v : Triple R) : rot v = origin ↔ v = axis v.x := by
    constructor
    · intro h
      have hz : tri (v.y + -v.x) = 𝟘 := congrArg Triple.z h
      have hy := eq_of_add_neg_eq_zero (tri_zero _ hz)
      have hx : tri v.y + v.z = 𝟘 := congrArg Triple.x h
      rw [hy] at hx
      exact triple_ext rfl hy (neg_eq_of_add_eq_zero hx).symm
    · intro h
      exact (congrArg rot h).trans (rot_axis v.x)

theorem sweep_fixed_iff (v : Triple R) : sweep16 v = map3 sixteen v ↔ v = axis v.x := by
    constructor
    · intro h
      have hx : (displacement v).x = 𝟘 := by
          change (sweep16 v).x + -sixteen v.x = 𝟘
          rw [h]
          exact add_neg_cancel _
      have hz : (displacement v).z = 𝟘 := by
          change (sweep16 v).z + -sixteen v.z = 𝟘
          rw [h]
          exact add_neg_cancel _
      have h1 : polyCheck (tri (displacement u).x + -(displacement u).z)
          (eight (tri (u.y + -u.x))) = true := by decide +kernel
      have h2 : polyCheck ((displacement u).x + -tri (displacement u).z)
          (sixteen (tri u.x + u.z)) = true := by decide +kernel
      have hy : eight (tri (v.y + -v.x)) = 𝟘 := by
          have hr : tri (displacement v).x + -(displacement v).z =
              eight (tri (v.y + -v.x)) := polyCheck_sound (val v) h1
          rw [← hr,hx,hz]
          simp only [tri,dbl,zero_add,neg_zero]
      have ht : sixteen (tri v.x + v.z) = 𝟘 := by
          have hr : (displacement v).x + -tri (displacement v).z =
              sixteen (tri v.x + v.z) := polyCheck_sound (val v) h2
          rw [← hr,hx,hz]
          simp only [tri,dbl,zero_add,neg_zero]
      have hxy := tri_zero _ (dbl_zero _ (dbl_zero _ (dbl_zero _ hy)))
      have hxz := dbl_zero _ (dbl_zero _ (dbl_zero _ (dbl_zero _ ht)))
      exact triple_ext rfl (eq_of_add_neg_eq_zero hxy) (neg_eq_of_add_eq_zero hxz).symm
    · intro h
      calc
          _ = sweep16 (axis v.x) := congrArg sweep16 h
          _ = map3 sixteen (axis v.x) := sweep_axis _
          _ = map3 sixteen v := congrArg (map3 sixteen) h.symm

theorem fixed_iff_zero (v : Triple R) :
    sweep16 v = map3 sixteen v ↔ rot v = origin :=
    (sweep_fixed_iff v).trans (rot_zero_iff v).symm

def harmonicPart {α : Type} [Add α] [Neg α] (v : Triple α) : Triple α :=
    ⟨v.x + -eight v.x + five (rot v).x, v.y + -eight v.y + five (rot v).y,
        v.z + -eight v.z + five (rot v).z⟩

theorem sweep_split (v : Triple R) :
    map3 dbl (sweep16 v) =
    ⟨(harmonicPart v).x+tri (read v),(harmonicPart v).y+tri (read v),
        (harmonicPart v).z + -nine (read v)⟩ := by
    have hx : polyCheck (dbl (sweep16 u).x) ((harmonicPart u).x+tri (read u)) = true := by
        decide +kernel
    have hy : polyCheck (dbl (sweep16 u).y) ((harmonicPart u).y+tri (read u)) = true := by
        decide +kernel
    have hz : polyCheck (dbl (sweep16 u).z) ((harmonicPart u).z + -nine (read u)) = true := by
        decide +kernel
    exact triple_ext (polyCheck_sound (val v) hx) (polyCheck_sound (val v) hy)
        (polyCheck_sound (val v) hz)

theorem sweep_oscillator (v : Triple R) (h : read v = 𝟘) :
    map3 dbl (sweep16 v) = harmonicPart v := by
    rw [sweep_split, h]
    simp only [tri,dbl,nine,neg_zero,add_zero]

theorem two_active_reads (x : R) (hx : x ≠ 𝟘) :
    sweep16 (axis x) = map3 sixteen (axis x) ∧
    pair z0 (axis x) ≠ 𝟘 ∧ pair z1 (axis x) ≠ 𝟘 := by
    have h0 : polyCheck (pair (⟨PE.zero,PE.one,PE.one⟩ : Triple PE) (axis u.x))
        (-dbl u.x) = true := by decide +kernel
    have h1 : polyCheck (pair (⟨PE.zero,-PE.one,PE.one⟩ : Triple PE) (axis u.x))
        (-four u.x) = true := by decide +kernel
    have r0 : pair z0 (axis x) = -dbl x := polyCheck_sound (lookup [x]) h0
    have r1 : pair z1 (axis x) = -four x := polyCheck_sound (lookup [x]) h1
    refine ⟨sweep_axis x, ?_, ?_⟩
    · intro h
      rw [r0] at h
      have hh := congrArg Neg.neg h
      rw [neg_neg,neg_zero] at hh
      exact hx (dbl_zero _ hh)
    · intro h
      rw [r1] at h
      have hh := congrArg Neg.neg h
      rw [neg_neg,neg_zero] at hh
      exact hx (dbl_zero _ (dbl_zero _ hh))

end LocalStar.Rootless.ResponseDynamics.Binary
