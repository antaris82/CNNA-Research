import Phase3_0211.A01ActualR249
import Phase3_0211.A01FiniteWitness
-- CL-28 (claim 38ab7be07f284e9390c8c3e56f9059b6): accepted candidate A01BinaryCalibration.lean, body verbatim (intra-candidate import renamed to the integrated module name).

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

private def A01n2 : TreeN := TreeN.succ TreeN.one
private def A01n3 : TreeN := TreeN.succ A01n2
private def A01n7 : TreeN := A01n3+A01n3+TreeN.one
private def A01n9 : TreeN := A01n7+A01n2
private def A01n10 : TreeN := TreeN.succ A01n9

def a01E (n : TreeN) : QStar := eps (K := QStar) n

private theorem a01E_add (m n : TreeN) : a01E m * a01E n = a01E (m+n) :=
  (eps_add (K := QStar) m n).symm

private theorem a01E_double (n : TreeN) : a01Two * a01E (TreeN.succ n) = a01E n := by
  unfold a01Two a01E
  rw [right_distrib, one_mul]
  exact eps_succ_add (K := QStar) n

private theorem a01_two_cast : a01Two = natCast (twoPow TreeN.one) := by
  rw [show twoPow TreeN.one = TreeN.one + TreeN.one from rfl, natCast_add, natCast_one]
  rfl

private theorem a01_eight_eps : inv a01Eight = a01E A01n3 := by
  unfold a01E eps a01Eight
  rw [a01_two_cast, ← natCast_mul, ← natCast_mul]
  rfl

private theorem a01_two_eps : inv a01Two = a01E TreeN.one := congrArg inv a01_two_cast

private theorem a01_geom_one (z : QStar) : a01Geom z TreeN.one = 𝟙 := by
  change 𝟙 + z * 𝟘 = 𝟙
  rw [mul_zero, add_zero]

private theorem a01_geom_two (z : QStar) : a01Geom z A01n2 = 𝟙 + z := by
  change 𝟙 + z * a01Geom z TreeN.one = 𝟙 + z
  rw [a01_geom_one, mul_one]

private theorem a01_binary_pre_factor (c : a01Child TreeN.zero) :
    r249P TreeN.zero * a01Square (a01AncestorScalar TreeN.zero TreeN.one [c] []) =
      a01E A01n7 := by
  rw [a01_binary_arity, a01AncestorScalar, a01_binary_ternary_energy, a01_binary_decay_one]
  change a01Two * a01Square (inv a01Eight * (inv a01Two * 𝟙)) = _
  rw [mul_one, a01_eight_eps, a01_two_eps, a01E_add]
  unfold a01Square
  rw [a01E_add]
  exact a01E_double A01n7

theorem a01_binary_root_child (c : a01Child TreeN.zero) :
    a01ConductanceWindow TreeN.zero TreeN.one [c] A01n2 =
      a01E A01n7 + a01E A01n10 := by
  rw [a01_window_conductance, a01_binary_pre_factor, a01_binary_ratio, a01_geom_two,
    left_distrib, mul_one, a01_eight_eps, a01E_add]
  rfl

theorem a01_binary_root_grandchild (c j : a01Child TreeN.zero) :
    a01ConductanceWindow TreeN.zero TreeN.one [c,j] TreeN.one = a01E A01n9 := by
  rw [a01_window_conductance, a01_binary_arity, a01_geom_one, mul_one]
  unfold a01AncestorScalar
  rw [a01_binary_ternary_energy, a01_binary_decay_two]
  change a01Two * a01Square (inv a01Eight * ((inv a01Two * inv a01Two) * 𝟙)) = _
  rw [mul_one, a01_eight_eps, a01_two_eps, a01E_add, a01E_add]
  unfold a01Square
  rw [a01E_add]
  exact a01E_double A01n9

theorem a01_binary_child_grandchild (c : a01Child TreeN.zero) :
    a01ConductanceWindow TreeN.zero TreeN.one [c] TreeN.one = a01E A01n7 := by
  rw [a01_window_conductance, a01_geom_one, mul_one, a01_binary_pre_factor]


def a01FixtureConductance (u v : A01.Vertex) : QStar :=
  match u,v with
  | none, some (c,none) | some (c,none), none =>
      a01ConductanceWindow TreeN.zero TreeN.one [c] A01n2
  | none, some (c,some d) | some (c,some d), none =>
      a01ConductanceWindow TreeN.zero TreeN.one [c,d] TreeN.one
  | some (c,none), some (e,some d) | some (e,some d), some (c,none) =>
      if c = e then a01ConductanceWindow TreeN.zero TreeN.one [d] TreeN.one else 𝟘
  | _, _ => 𝟘

private theorem a01_fixture_symm (u v : A01.Vertex) :
    a01FixtureConductance u v = a01FixtureConductance v u := by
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

theorem a01_actual_fixture_clears_denominator (u v : A01.Vertex) :
    a01FixtureConductance u v = A01.unit * A01.weight u v := by
  cases u with
  | none =>
    cases v with
    | none =>
      rw [A01.weight_same_level_zero _ _ rfl, mul_zero]
      rfl
    | some v =>
      obtain ⟨c,d⟩ := v
      cases d with
      | none =>
        change a01ConductanceWindow TreeN.zero TreeN.one [c] A01n2 = _
        rw [a01_binary_root_child, A01.weight_root_child]
        rfl
      | some d =>
        change a01ConductanceWindow TreeN.zero TreeN.one [c,d] TreeN.one = _
        rw [a01_binary_root_grandchild, A01.weight_root_grandchild]
        rfl
  | some u =>
    obtain ⟨c,d⟩ := u
    cases v with
    | none =>
      rw [a01_fixture_symm, A01.weight_symm]
      cases d with
      | none =>
        change a01ConductanceWindow TreeN.zero TreeN.one [c] A01n2 = _
        rw [a01_binary_root_child, A01.weight_root_child]
        rfl
      | some d =>
        change a01ConductanceWindow TreeN.zero TreeN.one [c,d] TreeN.one = _
        rw [a01_binary_root_grandchild, A01.weight_root_grandchild]
        rfl
    | some v =>
      obtain ⟨e,f⟩ := v
      cases d <;> cases f
      · rw [A01.weight_same_level_zero (some (c,none)) (some (e,none)) rfl, mul_zero]
        rfl
      · rename_i d
        change (if c = e then a01ConductanceWindow TreeN.zero TreeN.one [d] TreeN.one else 𝟘) = _
        by_cases h : c = e
        · subst e
          rw [ite_eq_left rfl, a01_binary_child_grandchild, A01.weight_child_grandchild]
          rfl
        · rw [ite_eq_right h, A01.weight_wrong_branch _ _ _ h, mul_zero]
      · rename_i d
        rw [a01_fixture_symm, A01.weight_symm]
        change (if e = c then a01ConductanceWindow TreeN.zero TreeN.one [d] TreeN.one else 𝟘) = _
        by_cases h : e = c
        · subst c
          rw [ite_eq_left rfl, a01_binary_child_grandchild, A01.weight_child_grandchild]
          rfl
        · rw [ite_eq_right h, A01.weight_wrong_branch _ _ _ h, mul_zero]
      · rename_i d f
        rw [A01.weight_same_level_zero (some (c,some d)) (some (e,some f)) rfl, mul_zero]
        rfl

def a01FixtureGrounded (u v : A01.Terminal) : QStar :=
  if u = v then A01.sumVertex (a01FixtureConductance (some u)) else
    -a01FixtureConductance (some u) (some v)

theorem a01_fixture_grounded_eq (u v : A01.Terminal) :
    a01FixtureGrounded u v = A01.actualGrounded u v := by
  unfold a01FixtureGrounded A01.actualGrounded A01.grounded
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [A01.sumVertex, a01_actual_fixture_clears_denominator, A01.sumTerminal_factor, left_distrib]
  · rw [ite_eq_right h, ite_eq_right h, a01_actual_fixture_clears_denominator, mul_neg]

theorem a01_response_grounded_right_inverse (u v : A01.Terminal) :
    A01.sumTerminal (fun k => a01FixtureGrounded u k * A01.actualInverse k v) =
      (if u = v then (𝟙 : QStar) else 𝟘) := by
  simp only [a01_fixture_grounded_eq, A01.actual_right_inverse]

theorem a01_response_grounded_left_inverse (u v : A01.Terminal) :
    A01.sumTerminal (fun k => A01.actualInverse u k * a01FixtureGrounded k v) =
      (if u = v then (𝟙 : QStar) else 𝟘) := by
  simp only [a01_fixture_grounded_eq, A01.actual_left_inverse]


theorem a01_fixture_root_child_hs (c : A01.Letter) (gU gV : QStar) :
    a01HSCutWindow TreeN.zero TreeN.one [] c gU gV A01n2 =
      a01FixtureConductance none (some (c,none)) * a01Square (gV + -gU) :=
  a01_hs_window_conductance TreeN.zero TreeN.one [] c gU gV A01n2

theorem a01_fixture_root_grandchild_hs (c d : A01.Letter) (gU gV : QStar) :
    a01HSCutWindow TreeN.zero TreeN.one [d] c gU gV TreeN.one =
      a01FixtureConductance none (some (c,some d)) * a01Square (gV + -gU) :=
  a01_hs_window_conductance TreeN.zero TreeN.one [d] c gU gV TreeN.one

theorem a01_fixture_child_grandchild_hs (c d : A01.Letter) (gU gV : QStar) :
    a01HSCutWindow TreeN.zero TreeN.one [] d gU gV TreeN.one =
      a01FixtureConductance (some (c,none)) (some (c,some d)) * a01Square (gV + -gU) := by
  rw [a01_hs_window_conductance]
  change _ = (if c = c then a01ConductanceWindow TreeN.zero TreeN.one [d] TreeN.one else 𝟘) * _
  rw [ite_eq_left rfl]


def a01FixtureCurrent (u : A01.Terminal) (v : A01.Vertex) : QStar :=
  match v with
  | none => 𝟘
  | some v => if u = v then 𝟙 else 𝟘

private theorem a01_fixture_green_column (u : A01.Terminal) (v : A01.Vertex) :
    A01.sumTerminal (fun k => a01FixtureGrounded u k * A01.green (some k) v) =
      a01FixtureCurrent u v := by
  cases v with
  | none =>
    have h : (fun k => a01FixtureGrounded u k * A01.green (some k) none) =
        (fun _ => (𝟘 : QStar)) := by
      funext k
      change a01FixtureGrounded u k * 𝟘 = 𝟘
      rw [mul_zero]
    rw [h, A01.sumTerminal_zero]
    rfl
  | some v =>
    exact a01_response_grounded_right_inverse u v

def a01FixtureVoltage (x y v : A01.Vertex) : QStar :=
  A01.green v x + -A01.green v y

theorem a01_fixture_dipole (x y : A01.Vertex) (u : A01.Terminal) :
    A01.sumTerminal (fun v => a01FixtureGrounded u v * a01FixtureVoltage x y (some v)) =
      a01FixtureCurrent u x + -a01FixtureCurrent u y := by
  simp only [a01FixtureVoltage, left_distrib, mul_neg, A01.sumTerminal_add, A01.sumTerminal_neg,
    a01_fixture_green_column]

theorem a01_fixture_dipole_grounded (x y : A01.Vertex) :
    a01FixtureVoltage x y none = 𝟘 := by
  cases x <;> cases y <;>
    exact (by change (𝟘 : QStar) + -𝟘 = 𝟘; rw [add_neg_cancel])

theorem a01_fixture_voltage_drop (x y : A01.Vertex) :
    a01FixtureVoltage x y x + -a01FixtureVoltage x y y = A01.resistance x y := by
  unfold a01FixtureVoltage A01.resistance
  rw [neg_add, neg_neg]
  simp only [add_assoc, add_comm, add_left_comm]

end LocalStar.Rootless
