import Phase3_0261.CL288NativeBinaryPhaseCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperEExact

local notation "Q" => QStar
abbrev Bits := List Bool

def bit : Bool → Q
  | false => 𝟘
  | true => 𝟙

def num : Bits → Q
  | [] => 𝟘
  | a::x => num x + num x + bit a

def bump : Bits → Bits
  | [] => [true]
  | false::x => true::x
  | true::x => false::bump x

theorem bump_ok (x : Bits) : num (bump x) = num x + 𝟙 := by
  induction x with
  | nil => simp only [bump,num,bit,zero_add]
  | cons a x ih =>
    cases a
    · simp only [bump,num,bit,add_zero]
    · simp only [bump,num,bit,add_zero,ih]
      rw [add_add_add_comm,← add_assoc]

def plus : Bits → Bits → Bits
  | [],y => y
  | a::x,[] => a::x
  | a::x,b::y =>
    let z := plus x y
    (a ^^ b) :: (if a && b then bump z else z)

theorem plus_ok (x y : Bits) : num (plus x y) = num x + num y := by
  induction x generalizing y with
  | nil => rw [plus,num,zero_add]
  | cons a x ih =>
    cases y with
    | nil => rw [plus,num,add_zero]
    | cons b y =>
      rw [num,num,add_add_add_comm,add_add_add_comm (num x)]
      cases a <;> cases b <;>
        simp only [plus,num,bit,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_true,
          ite_false,Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,
          bump_ok,ih,add_zero,zero_add]
      rw [add_add_add_comm]

def times : Bits → Bits → Bits
  | [],_ => []
  | a::x,y =>
    let z := false::times x y
    if a then plus z y else z

theorem times_ok (x y : Bits) : num (times x y) = num x * num y := by
  induction x with
  | nil => rw [times,num,zero_mul]
  | cons a x ih =>
    cases a <;> simp only [times, Bool.false_eq_true,ite_false,ite_true,plus_ok,num,ih,bit,
      right_distrib,one_mul,add_zero]

def emptyOrder : Bits → Ordering
  | [] => .eq
  | true::_ => .lt
  | false::xs => emptyOrder xs

def combine (a b : Bool) : Ordering → Ordering
  | .lt => .lt
  | .gt => .gt
  | .eq => if a then (if b then .eq else .gt) else (if b then .lt else .eq)

def cmp : Bits → Bits → Ordering
  | [],y => emptyOrder y
  | a::x,[] => combine a false (cmp x [])
  | a::x,b::y => combine a b (cmp x y)

def Order (a b : Q) : Ordering → Prop
  | .lt => a + 𝟙 ≤ b
  | .eq => a = b
  | .gt => b + 𝟙 ≤ a

private theorem bit_hi (a : Bool) : bit a ≤ 𝟙 := by
  cases a
  · exact TOField.le_of_lt TOField.zero_lt_one
  · exact TOField.le_refl _

private theorem bit_lo (a : Bool) : 𝟘 ≤ bit a := by
  cases a
  · exact TOField.le_refl _
  · exact TOField.le_of_lt TOField.zero_lt_one

private theorem lift_lt {x y : Q} (h : x + 𝟙 ≤ y) (a b : Bool) :
    (x+x+bit a)+𝟙 ≤ y+y+bit b := by
  have t := TOField.add_le_add h h
  rw [add_add_add_comm] at t
  rw [add_assoc]
  have u := TOField.add_le_add_left (x+x) (TOField.add_le_add_right 𝟙 (bit_hi a))
  have v := TOField.add_le_add_left (y+y) (bit_lo b)
  rw [add_zero] at v
  exact TOField.le_trans (TOField.le_trans u t) v

private theorem lift_order {x y : Q} {r : Ordering} (h : Order x y r) (a b : Bool) :
    Order (x+x+bit a) (y+y+bit b) (combine a b r) := by
  cases r
  · exact lift_lt h a b
  · change x = y at h
    rw [h]
    cases a <;> cases b
    · rfl
    · change y+y+𝟘+𝟙 ≤ y+y+𝟙
      rw [add_zero]
      exact TOField.le_refl _
    · change y+y+𝟘+𝟙 ≤ y+y+𝟙
      rw [add_zero]
      exact TOField.le_refl _
    · rfl
  · exact lift_lt h b a

private theorem nonneg_num (x : Bits) : 𝟘 ≤ num x := by
  induction x with
  | nil => exact TOField.le_refl _
  | cons a x ih =>
    have t := TOField.add_le_add (TOField.add_le_add ih ih) (bit_lo a)
    rwa [zero_add,zero_add] at t

private theorem empty_ok (y : Bits) : Order 𝟘 (num y) (emptyOrder y) := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    cases b
    · rw [emptyOrder,num,bit,add_zero]
      have h := TOField.add_le_add_left (num y) (nonneg_num y)
      rw [add_zero] at h
      cases he : emptyOrder y <;> rw [he] at ih
      · exact TOField.le_trans ih h
      · change 𝟘 = num y at ih
        rw [← ih,zero_add]
        rfl
      · have ht := TOField.lt_add_of_pos_right (x := num y) TOField.zero_lt_one
        exact False.elim (TOField.not_lt_of_le ih (TOField.lt_of_le_of_lt (nonneg_num y) ht))
    · have h := TOField.add_le_add (nonneg_num y) (nonneg_num y)
      rw [zero_add] at h
      exact TOField.add_le_add_right 𝟙 h

theorem cmp_ok (x y : Bits) : Order (num x) (num y) (cmp x y) := by
  induction x generalizing y with
  | nil => exact empty_ok y
  | cons a x ih =>
    cases y with
    | nil =>
      have t := lift_order (ih []) a false
      rw [num,bit,zero_add,zero_add] at t
      exact t
    | cons b y => exact lift_order (ih y) a b

def leDigits (x y : Bits) : Bool :=
  match cmp x y with
  | .gt => false
  | _ => true

theorem le_digits (x y : Bits) : leDigits x y = true ↔ num x ≤ num y := by
  have h := cmp_ok x y
  unfold leDigits
  cases e : cmp x y <;> rw [e] at h
  · have t := TOField.lt_add_of_pos_right (x := num x) TOField.zero_lt_one
    exact ⟨fun _ => TOField.le_trans (TOField.le_of_lt t) h,fun _ => rfl⟩
  · change num x = num y at h
    rw [h]
    exact ⟨fun _ => TOField.le_refl _,fun _ => rfl⟩
  · have t := TOField.lt_add_of_pos_right (x := num y) TOField.zero_lt_one
    exact ⟨fun e => (nomatch e),fun v => False.elim (TOField.not_lt_of_le v (TOField.lt_of_lt_of_le t h))⟩

end CNNA.PaperEExact
