import Init
namespace E2ExactOrientation
abbrev Q := Int × Int × Int × Int
def mul : Q → Q → Q
  | (a,b,c,d),(e,f,g,h) =>
    (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
def star : Q → Q
  | (a,b,c,d) => (a,-b,-c,-d)
def act (q p : Q) : Q := mul (mul q p) (star q)
def qi : Q := (0,1,0,0)
def qj : Q := (0,0,1,0)
def qk : Q := (0,0,0,1)
theorem halfTurns (x y z : Int) :
    act qi (0,x,y,z) = (0,x,-y,-z) ∧
    act qj (0,x,y,z) = (0,-x,y,-z) ∧
    act qk (0,x,y,z) = (0,-x,-y,z) := by
  simp only [act, qi, qj, qk, mul, star, Int.mul_zero, Int.zero_mul, Int.mul_one,
    Int.one_mul, Int.mul_neg, Int.zero_add, Int.add_zero, Int.sub_zero,
    Int.zero_sub, Int.neg_neg, Int.neg_zero, and_self]
theorem orderedLiftProduct : mul qi qk = star qj ∧ mul qk qi = qj := by decide
theorem liftCommutator (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    let a : Q := (0,s,0,0)
    let b : Q := (0,0,0,t)
    mul (mul (mul a b) (star a)) (star b) = ((-1 : Int),0,0,0) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide
theorem orientationControl :
    act (3,4,0,0) qj = (0,0,-7,24) ∧
    act (star (3,4,0,0)) qj = (0,0,-7,-24) := by decide
end E2ExactOrientation
#print axioms E2ExactOrientation.halfTurns
#print axioms E2ExactOrientation.orderedLiftProduct
#print axioms E2ExactOrientation.liftCommutator
#print axioms E2ExactOrientation.orientationControl
