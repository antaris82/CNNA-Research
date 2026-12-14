import Std

namespace CNNA.A01

def node (i : Fin 7) : List Bool :=
  #[[], [false], [true], [false,false], [false,true], [true,false], [true,true]][i.val]!

private def cuts : List (List Bool) :=
  [[false], [true], [false,false], [false,true], [true,false], [true,true],
    [false,false,false], [false,false,true], [false,true,false], [false,true,true],
    [true,false,false], [true,false,true], [true,true,false], [true,true,true]]

def strictPrefix (u w : List Bool) : Bool :=
  u.length < w.length && (w.take u.length == u)

private def amplitude (u v w : List Bool) : Int :=
  if u != v && strictPrefix u w && strictPrefix v w
  then (2 : Int) ^ (3 - ((w.length - u.length - 1) + (w.length - v.length - 1)))
  else 0

def scaledConductance (i j : Fin 7) : Int :=
  (cuts.map fun w => let x := amplitude (node i) (node j) w; x*x).sum

inductive EdgeClass where
  | none
  | rootChild
  | rootGrandchild
  | childGrandchild
  deriving DecidableEq

def edgeClass (i j : Fin 7) : EdgeClass :=
  let u := node i
  let v := node j
  if strictPrefix u v || strictPrefix v u then
    match min u.length v.length, max u.length v.length with
    | 0, 1 => .rootChild
    | 0, 2 => .rootGrandchild
    | 1, 2 => .childGrandchild
    | _, _ => .none
  else .none

def scaledClassConductance : EdgeClass → Int
  | .none => 0
  | .rootChild => 36
  | .rootGrandchild => 8
  | .childGrandchild => 32

theorem scaled_conductance_by_class :
    ∀ i j, scaledConductance i j = scaledClassConductance (edgeClass i j) := by decide

private def liftIndex (i : Fin 6) : Fin 7 := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def range6 : List (Fin 6) := List.finRange 6

def scaledGrounded (i j : Fin 6) : Int :=
  if i = j then ((List.finRange 7).map (scaledConductance (liftIndex i))).sum
  else -scaledConductance (liftIndex i) (liftIndex j)

def scaledGroundedInverse (i j : Fin 6) : Int :=
  let rows : Array (Array Int) := #[
    #[25600, 0, 20480, 20480, 0, 0],
    #[0, 25600, 0, 0, 20480, 20480],
    #[20480, 0, 47616, 16384, 0, 0],
    #[20480, 0, 16384, 47616, 0, 0],
    #[0, 20480, 0, 0, 47616, 16384],
    #[0, 20480, 0, 0, 16384, 47616]
  ]
  rows[i.val]![j.val]!

def scaledKronecker (i j : Fin 6) : Int := if i = j then 4096 * 305 else 0

theorem grounded_right_inverse :
    ∀ i j, (range6.map (fun k => scaledGrounded i k * scaledGroundedInverse k j)).sum =
      scaledKronecker i j := by decide

theorem grounded_left_inverse :
    ∀ i j, (range6.map (fun k => scaledGroundedInverse i k * scaledGrounded k j)).sum =
      scaledKronecker i j := by decide

private def terminal : Fin 7 → Option (Fin 6)
  | ⟨0, _⟩ => none
  | ⟨n+1, h⟩ => some ⟨n, Nat.lt_of_succ_lt_succ h⟩

private def green (i j : Fin 7) : Int :=
  match terminal i, terminal j with
  | some i, some j => scaledGroundedInverse i j
  | _, _ => 0

def scaledResistance (i j : Fin 7) : Int :=
  green i i + green j j - green i j - green j i

theorem four_point_values :
    scaledResistance 0 1 + scaledResistance 3 4 = 88064 ∧
    scaledResistance 0 3 + scaledResistance 1 4 = 79872 ∧
    scaledResistance 0 4 + scaledResistance 1 3 = 79872 := by decide

theorem four_point_unique_max :
    scaledResistance 0 3 + scaledResistance 1 4 < scaledResistance 0 1 + scaledResistance 3 4 ∧
    scaledResistance 0 4 + scaledResistance 1 3 < scaledResistance 0 1 + scaledResistance 3 4 := by decide

def TopTie (x y z : Int) : Prop :=
  (x = y ∧ z ≤ x) ∨ (x = z ∧ y ≤ x) ∨ (y = z ∧ x ≤ y)

theorem violates_four_point :
    ¬ TopTie (scaledResistance 0 1 + scaledResistance 3 4)
      (scaledResistance 0 3 + scaledResistance 1 4)
      (scaledResistance 0 4 + scaledResistance 1 3) := by
  unfold TopTie
  decide

end CNNA.A01

#print axioms CNNA.A01.grounded_right_inverse
#print axioms CNNA.A01.grounded_left_inverse
#print axioms CNNA.A01.four_point_values
#print axioms CNNA.A01.four_point_unique_max

#print axioms CNNA.A01.scaled_conductance_by_class
#print axioms CNNA.A01.violates_four_point
