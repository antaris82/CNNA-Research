import Foundation.Algebra
import PrimitiveTree.FiniteWords
import TreeAnalysis.RationalOrder
import DimensionFoundation.FiniteSums
import TreeAnalysis.DyadicPrecision
-- CL-28 (claim 38ab7be07f284e9390c8c3e56f9059b6): accepted candidate A01FiniteWitness.lean, body verbatim.

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless.A01

private abbrev n2 : TreeN := TreeN.succ (TreeN.succ TreeN.zero)

abbrev Letter := Child n2

def left : Letter := Child.zeroC UnitChild.only TreeN.one
def right : Letter := Child.shift UnitChild.only (Child.zeroC UnitChild.only TreeN.zero)

theorem letter_cases (c : Letter) : c = left ∨ c = right := by
  cases Child.zeroOrShift UnitChild.only c with
  | zero h => exact Or.inl h
  | shifted j h =>
    cases Child.zeroOrShift UnitChild.only j with
    | zero hj => exact Or.inr (h.trans (congrArg (Child.shift UnitChild.only) hj))
    | shifted k _ => exact (Child.zero_empty k).elim

abbrev Terminal := Letter × Option Letter
abbrev Vertex := Option Terminal

def word : Vertex → Word Letter
  | none => []
  | some (c, none) => [c]
  | some (c, some d) => [d,c]

def sumTerminal (F : Terminal → QStar) : QStar :=
  FinSum.sumC n2 (fun c => F (c,none) + FinSum.sumC n2 (fun d => F (c,some d)))

def sumVertex (F : Vertex → QStar) : QStar :=
  F none + sumTerminal (fun t => F (some t))

private def q (n : TreeN) : QStar := TreeQ.ofZ (TreeZ.ofN n)

private def n4 : TreeN := n2+n2
private def n8 : TreeN := n4+n4
private def n9 : TreeN := TreeN.succ n8
private def n10 : TreeN := n8+n2
private def n25 : TreeN := n9+n8+n8
private def n32 : TreeN := n8*n4
private def n40 : TreeN := n8*(n4+TreeN.one)
private def n50 : TreeN := n25*n2
private def n93 : TreeN := n50+n40+n2+TreeN.one
private def n610 : TreeN := (n50+n10+TreeN.one)*n10

private def z (n : TreeN) : TreeZ := TreeZ.ofN n

private def sumTerminalZ (F : Terminal → TreeZ) : TreeZ :=
  (F (left,none) + ((TreeZ.zeroZ + F (left,some left)) + F (left,some right))) +
  (F (right,none) + ((TreeZ.zeroZ + F (right,some left)) + F (right,some right)))

private def weightZ (u v : Vertex) : TreeZ :=
  match u,v with
  | none, some (_,none) | some (_,none), none => z n9
  | none, some (_,some _) | some (_,some _), none => z n2
  | some (c,none), some (d,some _) | some (d,some _), some (c,none) =>
      if c = d then z n8 else TreeZ.zeroZ
  | _, _ => TreeZ.zeroZ

def weight (u v : Vertex) : QStar := TreeQ.ofZ (weightZ u v)

private def groundedZ (u v : Terminal) : TreeZ :=
  if u = v then weightZ (some u) none + sumTerminalZ (fun t => weightZ (some u) (some t))
  else -weightZ (some u) (some v)

private def inverseZ (u v : Terminal) : TreeZ :=
  if u.1 = v.1 then
    match u.2,v.2 with
    | none,none => z n50
    | none,some _ | some _,none => z n40
    | some c,some d => if c = d then z n93 else z n32
  else TreeZ.zeroZ

private def deltaZ (u v : Terminal) : TreeZ :=
  if u = v then z n610 else TreeZ.zeroZ

private theorem eqQ {x y : QStar} (h : @decide (x = y) (decEqK x y) = true) : x = y :=
  of_decide_eq_true (inst := decEqK _ _) h

private theorem zero_cast : TreeQ.ofZ (α := ChildOmega) TreeZ.zeroZ = 𝟘 := eqQ rfl

private theorem cast_neg (x : TreeZ) :
    TreeQ.ofZ (α := ChildOmega) (-x) = -TreeQ.ofZ x := by
  apply eq_of_add_neg_eq_zero
  rw [neg_neg, ← TreeQ.ofZ_add, TreeZ.neg_add_cancel', zero_cast]

private theorem sumTerminal_expand (F : Terminal → QStar) :
    sumTerminal F =
      ((𝟘 + (F (left,none) + ((𝟘 + F (left,some left)) + F (left,some right)))) +
        (F (right,none) + ((𝟘 + F (right,some left)) + F (right,some right)))) := rfl

private theorem sumTerminal_cast (F : Terminal → TreeZ) :
    sumTerminal (fun u => TreeQ.ofZ (F u)) = TreeQ.ofZ (sumTerminalZ F) := by
  simp only [sumTerminal_expand,sumTerminalZ, TreeQ.ofZ_add, zero_cast, zero_add]

def grounded (u v : Terminal) : QStar :=
  if u = v then sumVertex (weight (some u)) else -weight (some u) (some v)

def inverseNumerator (u v : Terminal) : QStar := TreeQ.ofZ (inverseZ u v)
def delta610 (u v : Terminal) : QStar := TreeQ.ofZ (deltaZ u v)

private theorem grounded_cast (u v : Terminal) : grounded u v = TreeQ.ofZ (groundedZ u v) := by
  by_cases h : u = v
  · rw [grounded, groundedZ, ite_eq_left h, ite_eq_left h, sumVertex, show weight = (fun a b => TreeQ.ofZ (weightZ a b)) from rfl, sumTerminal_cast,
      TreeQ.ofZ_add]
  · rw [grounded, groundedZ, ite_eq_right h, ite_eq_right h, weight, cast_neg]

private theorem productZ (u v : Terminal) :
    sumTerminalZ (fun k => groundedZ u k * inverseZ k v) = deltaZ u v := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  rcases letter_cases i with rfl | rfl <;> rcases letter_cases j with rfl | rfl <;>
    rcases a with _ | a <;> rcases b with _ | b
  all_goals try rcases letter_cases a with rfl | rfl
  all_goals try rcases letter_cases b with rfl | rfl
  all_goals decide +kernel

theorem grounded_mul_num (u v : Terminal) :
    sumTerminal (fun k => grounded u k * inverseNumerator k v) = delta610 u v := by
  simp only [grounded_cast, inverseNumerator, ← TreeQ.ofZ_mul, sumTerminal_cast, productZ, delta610]


private theorem productZReverse (u v : Terminal) :
    sumTerminalZ (fun k => inverseZ u k * groundedZ k v) = deltaZ u v := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  rcases letter_cases i with rfl | rfl <;> rcases letter_cases j with rfl | rfl <;>
    rcases a with _ | a <;> rcases b with _ | b
  all_goals try rcases letter_cases a with rfl | rfl
  all_goals try rcases letter_cases b with rfl | rfl
  all_goals decide +kernel

theorem num_mul_grounded (u v : Terminal) :
    sumTerminal (fun k => inverseNumerator u k * grounded k v) = delta610 u v := by
  simp only [grounded_cast, inverseNumerator, ← TreeQ.ofZ_mul, sumTerminal_cast, productZReverse, delta610]

def unit : QStar := eps (K := QStar) n10
def normalizer : QStar := unit * q n610
def actualGrounded (u v : Terminal) : QStar := unit * grounded u v
def actualInverse (u v : Terminal) : QStar := inv normalizer * inverseNumerator u v

private theorem q_cast (n : TreeN) : q n = natCast (K := QStar) n :=
  (TreeQ.natCast_eq_ofZ (α := ChildOmega) n).symm

private theorem q_pos {n : TreeN} (h : TreeN.PathLT TreeN.zero n) : 𝟘 < q n := by
  rw [q_cast]
  exact natCast_pos h

theorem normalizer_pos : 𝟘 < normalizer :=
  mul_pos (eps_pos _) (q_pos (by decide +kernel))

theorem sumTerminal_factor (a : QStar) (F : Terminal → QStar) :
    sumTerminal (fun t => a * F t) = a * sumTerminal F := by
  unfold sumTerminal
  rw [← FinSum.sumC_mul_left]
  apply FinSum.sumC_congr
  intro c
  rw [FinSum.sumC_mul_left, left_distrib]

private theorem normalized_delta (u v : Terminal) :
    (unit * inv normalizer) * delta610 u v = (if u = v then (𝟙 : QStar) else 𝟘) := by
  by_cases h : u = v
  · rw [delta610, deltaZ, ite_eq_left h, ite_eq_left h]
    change unit * inv normalizer * q n610 = 𝟙
    rw [mul_right_comm, ← normalizer]
    exact mul_inv_cancel' (Ne.symm (ne_of_lt normalizer_pos))
  · rw [delta610, deltaZ, ite_eq_right h, ite_eq_right h, zero_cast, mul_zero]

theorem actual_right_inverse (u v : Terminal) :
    sumTerminal (fun k => actualGrounded u k * actualInverse k v) =
      (if u = v then (𝟙 : QStar) else 𝟘) := by
  unfold actualGrounded actualInverse
  have he : (fun k => (unit * grounded u k) * (inv normalizer * inverseNumerator k v)) =
      (fun k => (unit * inv normalizer) * (grounded u k * inverseNumerator k v)) := by
    funext k
    simp only [mul_assoc, mul_left_comm]
  rw [he, sumTerminal_factor, grounded_mul_num, normalized_delta]

theorem actual_left_inverse (u v : Terminal) :
    sumTerminal (fun k => actualInverse u k * actualGrounded k v) =
      (if u = v then (𝟙 : QStar) else 𝟘) := by
  unfold actualGrounded actualInverse
  have he : (fun k => (inv normalizer * inverseNumerator u k) * (unit * grounded k v)) =
      (fun k => (unit * inv normalizer) * (inverseNumerator u k * grounded k v)) := by
    funext k
    simp only [mul_assoc, mul_left_comm]
  rw [he, sumTerminal_factor, num_mul_grounded, normalized_delta]

private def greenZ (u v : Vertex) : TreeZ :=
  match u,v with
  | some i,some j => inverseZ i j
  | _,_ => TreeZ.zeroZ

def green (u v : Vertex) : QStar :=
  match u,v with
  | some i,some j => actualInverse i j
  | _,_ => 𝟘

private theorem green_cast (u v : Vertex) : green u v = inv normalizer * TreeQ.ofZ (greenZ u v) := by
  cases u <;> cases v
  · change (𝟘 : QStar) = inv normalizer * TreeQ.ofZ TreeZ.zeroZ
    rw [zero_cast, mul_zero]
  · change (𝟘 : QStar) = inv normalizer * TreeQ.ofZ TreeZ.zeroZ
    rw [zero_cast, mul_zero]
  · change (𝟘 : QStar) = inv normalizer * TreeQ.ofZ TreeZ.zeroZ
    rw [zero_cast, mul_zero]
  · rfl

private def resistanceZ (u v : Vertex) : TreeZ :=
  greenZ u u + greenZ v v + -greenZ u v + -greenZ v u

def resistance (u v : Vertex) : QStar := green u u + green v v + -green u v + -green v u

private theorem resistance_cast (u v : Vertex) :
    resistance u v = inv normalizer * TreeQ.ofZ (resistanceZ u v) := by
  simp only [resistance, resistanceZ, green_cast, TreeQ.ofZ_add, cast_neg, left_distrib, mul_neg]

def A : Vertex := none
def B : Vertex := some (left,none)
def C : Vertex := some (left,some left)
def D : Vertex := some (left,some right)
private def n156 : TreeN := n50+n50+n50+n4+n2
private def n172 : TreeN := n156+n8+n8

private theorem quadZ₁ : resistanceZ A B + resistanceZ C D = z n172 := by decide +kernel
private theorem quadZ₂ : resistanceZ A C + resistanceZ B D = z n156 := by decide +kernel
private theorem quadZ₃ : resistanceZ A D + resistanceZ B C = z n156 := by decide +kernel

theorem four_point_values :
    resistance A B + resistance C D = inv normalizer * natCast n172 ∧
    resistance A C + resistance B D = inv normalizer * natCast n156 ∧
    resistance A D + resistance B C = inv normalizer * natCast n156 := by
  simp only [resistance_cast, ← left_distrib, ← TreeQ.ofZ_add, quadZ₁, quadZ₂, quadZ₃, ← q_cast]
  exact ⟨rfl, rfl, rfl⟩

def TopTie (x y z : QStar) : Prop :=
  (x = y ∧ z ≤ x) ∨ (x = z ∧ y ≤ x) ∨ (y = z ∧ x ≤ y)

theorem violates_four_point :
    ¬ TopTie (resistance A B + resistance C D)
      (resistance A C + resistance B D) (resistance A D + resistance B C) := by
  obtain ⟨h₁,h₂,h₃⟩ := four_point_values
  rw [h₁,h₂,h₃]
  have hpos := inv_pos normalizer_pos
  have hs : natCast (K := QStar) n156 < natCast n172 := natCast_lt (by decide +kernel)
  have h : inv normalizer * natCast n156 < inv normalizer * natCast n172 :=
    lt_of_le_of_ne (TOField.mul_le_mul_of_nonneg_left (le_of_lt hpos) (le_of_lt hs))
      (fun he => (ne_of_lt hs) (mul_left_cancel' (Ne.symm (ne_of_lt hpos)) he))
  intro e
  rcases e with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,e⟩
  · exact (ne_of_lt h) e.symm
  · exact (ne_of_lt h) e.symm
  · exact h e

theorem weight_root_child (c : Letter) :
    unit * weight none (some (c,none)) =
      eps (K := QStar) (TreeN.succ TreeN.one + TreeN.succ TreeN.one +
        TreeN.succ TreeN.one + TreeN.one) + unit := by
  change unit * q n9 = eps (K := QStar) (n4+n2+TreeN.one) + unit
  have h9 : q n9 = natCast (K := QStar) (twoPow (TreeN.succ n2)) + 𝟙 := by
    rw [q_cast, show n9 = twoPow (TreeN.succ n2) + TreeN.one from rfl, natCast_add, natCast_one]
  rw [h9, left_distrib, mul_one, mul_comm unit, unit]
  exact congrArg (fun x => x + eps (K := QStar) n10)
    (natCast_twoPow_mul_eps_add (K := QStar) (n4+n2+TreeN.one) (TreeN.succ n2))

theorem weight_root_grandchild (c d : Letter) :
    unit * weight none (some (c,some d)) =
      eps (K := QStar) (n8+TreeN.one) := by
  change unit * q n2 = _
  rw [q_cast, mul_comm, unit]
  exact natCast_twoPow_mul_eps_add (K := QStar) (n8+TreeN.one) TreeN.one

theorem weight_child_grandchild (c d : Letter) :
    unit * weight (some (c,none)) (some (c,some d)) =
      eps (K := QStar) (n4+n2+TreeN.one) := by
  change unit * TreeQ.ofZ (if c = c then z n8 else TreeZ.zeroZ) = _
  rw [ite_eq_left rfl]
  change unit * q n8 = _
  rw [q_cast, mul_comm, unit]
  exact natCast_twoPow_mul_eps_add (K := QStar) (n4+n2+TreeN.one) (TreeN.succ n2)

theorem weight_wrong_branch (c e d : Letter) (h : c ≠ e) :
    weight (some (c,none)) (some (e,some d)) = 𝟘 := by
  change TreeQ.ofZ (if c = e then z n8 else TreeZ.zeroZ) = _
  rw [ite_eq_right h, zero_cast]

theorem weight_symm (u v : Vertex) : weight u v = weight v u := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => obtain ⟨j,b⟩ := v; cases b <;> rfl
  | some u =>
    obtain ⟨i,a⟩ := u
    cases v with
    | none => cases a <;> rfl
    | some v => obtain ⟨j,b⟩ := v; cases a <;> cases b <;> rfl

theorem weight_same_level_zero (u v : Vertex) (h : Word.depth (word u) = Word.depth (word v)) :
    weight u v = 𝟘 := by
  cases u with
  | none =>
    cases v with
    | none => exact zero_cast
    | some v => obtain ⟨j,b⟩ := v; cases b <;> cases h
  | some u =>
    obtain ⟨i,a⟩ := u
    cases v with
    | none => cases a <;> cases h
    | some v =>
      obtain ⟨j,b⟩ := v
      cases a <;> cases b
      · exact zero_cast
      · cases h
      · cases h
      · exact zero_cast


theorem word_injective {u v : Vertex} (h : word u = word v) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => obtain ⟨j,b⟩ := v; cases b <;> cases h
  | some u =>
    obtain ⟨i,a⟩ := u
    cases v with
    | none => cases a <;> cases h
    | some v =>
      obtain ⟨j,b⟩ := v
      cases a <;> cases b <;> cases h <;> rfl

theorem word_complete (w : Word Letter) (h : TreeN.PathLE (Word.depth w) n2) :
    ∃ v, word v = w := by
  cases w with
  | nil => exact ⟨none,rfl⟩
  | cons c w =>
    cases w with
    | nil => exact ⟨some (c,none),rfl⟩
    | cons d w =>
      cases w with
      | nil => exact ⟨some (d,some c),rfl⟩
      | cons e w =>
        change TreeN.PathLE (TreeN.succ (TreeN.succ (TreeN.succ (Word.depth w)))) n2 at h
        cases h with
        | succ_le _ _ h₁ =>
          cases h₁ with
          | succ_le _ _ h₂ => cases h₂


theorem sumTerminal_add (F G : Terminal → QStar) :
    sumTerminal (fun t => F t + G t) = sumTerminal F + sumTerminal G := by
  simp only [sumTerminal, FinSum.sumC_add, add_add_add_comm]

theorem sumTerminal_neg (F : Terminal → QStar) :
    sumTerminal (fun t => -F t) = -sumTerminal F := by
  unfold sumTerminal
  rw [← FinSum.sumC_neg]
  apply FinSum.sumC_congr
  intro j
  rw [FinSum.sumC_neg, neg_add]

theorem sumTerminal_zero : sumTerminal (fun _ => 𝟘) = 𝟘 := by
  simp only [sumTerminal, FinSum.sumC_zero, add_zero]

end LocalStar.Rootless.A01
