import A01ActualR249
import A01FiniteWitness

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

abbrev a01ZeroChild : a01Child TreeN.zero := ⟨TreeN.zero, TreeN.zero_lt_succ _⟩

private theorem a01_qeq {x y : QStar} (h : @decide (x = y) (decEqK x y) = true) : x = y :=
  of_decide_eq_true (inst := decEqK _ _) h

def a01Two : QStar := 𝟙 + 𝟙
def a01Eight : QStar := a01Two * (a01Two * a01Two)

theorem a01_binary_ternary_energy :
    r248CEnergy TreeN.zero TreeN.one = inv a01Eight := a01_qeq rfl

theorem a01_binary_ratio :
    a01Ratio TreeN.zero = inv a01Eight := a01_qeq rfl

theorem a01_binary_arity :
    r249P TreeN.zero = a01Two := a01_qeq rfl

theorem a01_binary_decay_one (c : a01Child TreeN.zero) :
    a01Decay TreeN.zero [c] = inv a01Two := by
  rw [a01_decay_cons]
  change inv (r249P TreeN.zero)*𝟙 = inv a01Two
  rw [a01_binary_arity, mul_one]

theorem a01_binary_decay_two (c j : a01Child TreeN.zero) :
    a01Decay TreeN.zero [c,j] = inv a01Two * inv a01Two := by
  rw [a01_decay_cons, a01_binary_arity, a01_binary_decay_one]

def a01N (n : Nat) : TreeN := List.replicate n UnitChild.only
def a01E (n : Nat) : QStar := eps (K := QStar) (a01N n)

private theorem a01E_add (m n : Nat) : a01E m * a01E n = a01E (m+n) := by
  have ha : a01N (m+n) = a01N m + a01N n := by
    induction m with
    | zero => rw [Nat.zero_add]; rfl
    | succ m ih =>
      rw [Nat.succ_add]
      change UnitChild.only :: a01N (m+n) = UnitChild.only :: (a01N m + a01N n)
      rw [ih]
  unfold a01E
  rw [ha, eps_add]

private theorem a01E_double (n : Nat) : a01Two * a01E (n+1) = a01E n := by
  unfold a01Two a01E
  rw [right_distrib, one_mul]
  exact eps_succ_add (K := QStar) (a01N n)

set_option maxRecDepth 4096 in
private theorem a01_eight_eps : inv a01Eight = a01E 3 := a01_qeq rfl
private theorem a01_two_eps : inv a01Two = a01E 1 := a01_qeq rfl

private theorem a01_geom_one (z : QStar) : a01Geom z 1 = 𝟙 := by
  rw [a01Geom, a01Geom, mul_zero, add_zero]

private theorem a01_geom_two (z : QStar) : a01Geom z 2 = 𝟙 + z := by
  rw [a01Geom, a01_geom_one, mul_one]

private theorem a01_binary_pre_factor (c : a01Child TreeN.zero) :
    r249P TreeN.zero * a01Square (a01AncestorScalar TreeN.zero TreeN.one [c] []) =
      a01E 7 := by
  rw [a01_binary_arity, a01AncestorScalar, a01_binary_ternary_energy, a01_binary_decay_one]
  change a01Two * a01Square (inv a01Eight * (inv a01Two * 𝟙)) = _
  rw [mul_one, a01_eight_eps, a01_two_eps, a01E_add]
  unfold a01Square
  rw [a01E_add]
  exact a01E_double 7

theorem a01_binary_root_child (c : a01Child TreeN.zero) :
    a01ConductanceWindow TreeN.zero TreeN.one [c] 2 =
      a01E 7 + a01E 10 := by
  rw [a01_window_conductance, a01_binary_pre_factor, a01_binary_ratio, a01_geom_two,
    left_distrib, mul_one, a01_eight_eps, a01E_add]

theorem a01_binary_root_grandchild (c j : a01Child TreeN.zero) :
    a01ConductanceWindow TreeN.zero TreeN.one [c,j] 1 = a01E 9 := by
  rw [a01_window_conductance, a01_binary_arity, a01_geom_one, mul_one]
  unfold a01AncestorScalar
  rw [a01_binary_ternary_energy, a01_binary_decay_two]
  change a01Two * a01Square (inv a01Eight * ((inv a01Two * inv a01Two) * 𝟙)) = _
  rw [mul_one, a01_eight_eps, a01_two_eps, a01E_add, a01E_add]
  unfold a01Square
  rw [a01E_add]
  exact a01E_double 9

theorem a01_binary_child_grandchild (c : a01Child TreeN.zero) :
    a01ConductanceWindow TreeN.zero TreeN.one [c] 1 = a01E 7 := by
  rw [a01_window_conductance, a01_geom_one, mul_one, a01_binary_pre_factor]

private theorem a01E_7_to_12 : a01E 7 = natCast (a01N 32) * a01E 12 :=
  (natCast_twoPow_mul_eps_add (K := QStar) (a01N 7) (a01N 5)).symm

private theorem a01E_10_to_12 : a01E 10 = natCast (a01N 4) * a01E 12 :=
  (natCast_twoPow_mul_eps_add (K := QStar) (a01N 10) (a01N 2)).symm

private theorem a01E_9_to_12 : a01E 9 = natCast (a01N 8) * a01E 12 :=
  (natCast_twoPow_mul_eps_add (K := QStar) (a01N 9) (a01N 3)).symm

def a01FixtureCoefficient (i j : Fin 7) : QStar :=
  match CNNA.A01.edgeClass i j with
  | .none => 𝟘
  | .rootChild => a01ConductanceWindow TreeN.zero TreeN.one [a01ZeroChild] 2
  | .rootGrandchild => a01ConductanceWindow TreeN.zero TreeN.one [a01ZeroChild,a01ZeroChild] 1
  | .childGrandchild => a01ConductanceWindow TreeN.zero TreeN.one [a01ZeroChild] 1

theorem a01_actual_fixture_clears_denominator (i j : Fin 7) :
    a01FixtureCoefficient i j =
      natCast (a01N (CNNA.A01.scaledConductance i j).toNat) * a01E 12 := by
  unfold a01FixtureCoefficient
  rw [CNNA.A01.scaled_conductance_by_class i j]
  cases CNNA.A01.edgeClass i j with
  | none => exact (zero_mul _).symm
  | rootChild =>
    change a01ConductanceWindow TreeN.zero TreeN.one [a01ZeroChild] 2 =
      natCast (a01N 32 + a01N 4) * a01E 12
    rw [a01_binary_root_child, a01E_7_to_12, a01E_10_to_12, natCast_add, right_distrib]
  | rootGrandchild =>
    rw [a01_binary_root_grandchild, a01E_9_to_12]
    rfl
  | childGrandchild =>
    rw [a01_binary_child_grandchild, a01E_7_to_12]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.a01_binary_root_child
#print axioms LocalStar.Rootless.a01_binary_root_grandchild
#print axioms LocalStar.Rootless.a01_binary_child_grandchild

#print axioms LocalStar.Rootless.a01_actual_fixture_clears_denominator
