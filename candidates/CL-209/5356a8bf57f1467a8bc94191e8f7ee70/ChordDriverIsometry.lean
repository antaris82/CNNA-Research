import ChordFiveCycle
import Phase3_0152.PrimitiveWordEval

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordDriverIsometry
open ChordFiveCycle RationalChordSampler PolyId
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "C" => natCast (K := QStar)
local notation "v" => PE.var o
local notation "pTwo" => (PE.one+PE.one)
local notation "pFour" => (pTwo*pTwo)
local notation "pEight" => (pTwo*pFour)

def q : r173RotationCoord := ffFoilAdjacentCoord reference
def V : r173RotationCoord := r173RotationMul q q
def V₂ : r173RotationCoord := r173RotationMul V V

theorem q_unit : r173RotationUnit q :=
  r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes reference ⟨o,TreeN.zero_lt_succ _⟩)

theorem V_unit : r173RotationUnit V := r173Rotation_mul_unit q q q_unit q_unit

theorem square_real (r : r173RotationCoord) (h : r173RotationUnit r) :
    (r173RotationMul r r).1 = (r.1*r.1+r.1*r.1)+ -𝟙 := by
  change r.1*r.1+r.2*r.2 = 𝟙 at h
  change r.1*r.1 + -(r.2*r.2) = _
  rw [← h,neg_add,add_assoc,← add_assoc (r.1*r.1) (-(r.1*r.1)),add_neg_cancel,zero_add]

private theorem double_scalar_cert : polyCheck
    (((pTwo*v + -PE.one)*(pTwo*v + -PE.one) +
      (pTwo*v + -PE.one)*(pTwo*v + -PE.one)) + -PE.one)
    (PE.one + -(pEight*((PE.one + -v)*v))) = true := by decide +kernel

theorem double_scalar (l : F) :
    (((𝟙+𝟙)*l + -𝟙)*((𝟙+𝟙)*l + -𝟙) +
      ((𝟙+𝟙)*l + -𝟙)*((𝟙+𝟙)*l + -𝟙)) + -𝟙 =
    𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*((𝟙 + -l)*l)) :=
  polyCheck_sound (ρ := lookup [l]) double_scalar_cert

def twice : Q := 𝟙+𝟙
def half : Q := inv twice

theorem twice_pos : (𝟘 : Q) < twice := by
  unfold twice
  exact TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right TOField.zero_le_one)

theorem half_pos : (𝟘 : Q) < half := TOField.inv_pos twice_pos

theorem half_le_one : half ≤ (𝟙 : Q) := by
  have hh : (𝟙 : Q) ≤ twice := TOField.le_add_of_nonneg_right TOField.zero_le_one
  have h := TOField.inv_le_inv TOField.zero_lt_one hh
  rw [inv_one] at h
  exact h

theorem tick_pos : (𝟘 : Q) < rationalTick := by
  unfold rationalTick
  exact TOField.mul_pos (TOField.natCast_pos (TreeN.lt_of_lt_of_le
    (TreeN.zero_lt_succ o) (by decide +kernel))) (TOField.inv_pos round_pos)

theorem tick_lt_one : rationalTick < (𝟙 : Q) := by
  have h : TreeN.PathLT cycleBlocks cycleRounds := by decide +kernel
  have hh := TOField.mul_lt_mul_of_pos_left (TOField.inv_pos round_pos)
    (TOField.natCast_lt (K := Q) h)
  rw [inv_mul_cancel' (TOField.ne_of_lt round_pos).symm,mul_comm (inv (C cycleRounds))] at hh
  exact hh

def loss : Q := half*(rationalTick*rationalTick)
def a : Q := 𝟙 + -loss

theorem loss_pos : (𝟘 : Q) < loss := TOField.mul_pos half_pos (TOField.mul_pos tick_pos tick_pos)

theorem loss_lt_one : loss < (𝟙 : Q) := by
  have h : rationalTick*rationalTick < (𝟙 : Q) := by
    have hh := TOField.mul_lt_mul_of_pos_left tick_pos tick_lt_one
    rw [mul_one] at hh
    exact TOField.lt_trans hh tick_lt_one
  have hg := TOField.mul_lt_mul_of_pos_left half_pos h
  rw [mul_one] at hg
  exact TOField.lt_of_lt_of_le hg half_le_one

theorem a_pos : (𝟘 : Q) < a := by
  have hh := TOField.add_lt_add_right (-loss) loss_lt_one
  rw [add_neg_cancel] at hh
  exact hh

theorem a_lt_one : a < (𝟙 : Q) := by
  have hh := TOField.add_lt_add_right (-loss) loss_pos
  rw [zero_add,add_neg_cancel] at hh
  have h := TOField.add_lt_add_left 𝟙 hh
  rw [add_zero] at h
  exact h

theorem V_first : V.1 = ofQ a := by
  unfold V
  rw [square_real q q_unit]
  change (((𝟙+𝟙 : F)*ofQ (ffGapAdjacent reference) + -𝟙)*
        ((𝟙+𝟙 : F)*ofQ (ffGapAdjacent reference) + -𝟙) +
      ((𝟙+𝟙 : F)*ofQ (ffGapAdjacent reference) + -𝟙)*
        ((𝟙+𝟙 : F)*ofQ (ffGapAdjacent reference) + -𝟙)) + -𝟙 = _
  rw [double_scalar]
  have h : loss = (twice*(twice*twice))*ffAngleEnergyQ (ffGapAdjacent reference) := by
    unfold loss
    rw [← tick_squared]
    unfold chordSq
    have hfour : RationalChordSampler.four = twice*twice := by
      rw [ChordFiveCycle.four_eq,← ChordFiveCycle.two_square]
      change _ = (C twoCount)*(C twoCount)
      have htc : C twoCount = twice := by
        change C (TreeN.one+TreeN.one) = _
        rw [TOField.natCast_add,TOField.natCast_one]
        rfl
      rw [htc]
    rw [hfour]
    unfold half
    simp only [mul_assoc]
    rw [← mul_assoc (inv twice) twice,inv_mul_cancel' (TOField.ne_of_lt twice_pos).symm,one_mul]
  unfold a
  rw [h,ofQ_add,ofQ_one,ofQ_neg,ofQ_mul,ofQ_mul,ofQ_mul]
  unfold twice ffAngleEnergyQ
  rw [ofQ_add,ofQ_one,ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]

private theorem mismatch_cert : polyCheck
    ((PE.one + -v)*(pTwo*v+PE.one))
    (v + -((v*v+v*v)+ -PE.one)) = true := by decide +kernel

theorem overlap_scalar (z : F) (ha : 𝟘 < z) (hb : z < 𝟙) :
    (z*z+z*z)+ -𝟙 < z := by
  have h₀ : (𝟘 : F) < 𝟙 + -z := by
    have he := TreeR.add_lt_add_right (-z) hb
    rw [add_neg_cancel] at he
    exact he
  have h₁ : (𝟘 : F) < (𝟙+𝟙)*z+𝟙 := by
    have htwo : (𝟘 : F) < 𝟙+𝟙 := ofQ_lt_ofQ twice_pos
    exact TreeR.lt_of_lt_of_le (TreeR.mul_pos htwo ha)
      (by have h := TreeR.add_le_add_left ((𝟙+𝟙)*z) (TreeR.le_of_lt TreeR.zero_lt_one)
          rw [add_zero] at h
          exact h)
  have he : (𝟙 + -z)*((𝟙+𝟙)*z+𝟙) = z + -((z*z+z*z)+ -𝟙) :=
    polyCheck_sound (ρ := lookup [z]) mismatch_cert
  have hh := TreeR.mul_pos h₀ h₁
  rw [he] at hh
  change RPos (z + -((z*z+z*z)+ -𝟙))
  change RPos ((z + -((z*z+z*z)+ -𝟙))+ -𝟘) at hh
  rw [neg_zero,add_zero] at hh
  exact hh

theorem overlap_strict : V₂.1 < V.1 := by
  change (r173RotationMul V V).1 < V.1
  rw [square_real V V_unit,V_first]
  exact overlap_scalar (ofQ a) (ofQ_lt_ofQ a_pos) (ofQ_lt_ofQ a_lt_one)

def point (p : N) (c : Child (r248Arity reference)) (r : r173RotationCoord) : H p :=
  ffFoilAdjacentChart p reference c r.1 r.2

def localResponse (p : N) (c : Child (r248Arity reference)) (x : H p) : H p :=
  omegaHaarCompletion_responseStep p (r249Base p reference) (r249Deep p reference (s reference) [c]) x

theorem actual_double (p : N) (c : Child (r248Arity reference)) (r : r173RotationCoord) :
    localResponse p c (localResponse p c (point p c r)) = point p c (r173RotationMul V r) := by
  have h := ff_foil_adjacent_actual_iterate p reference c twoCount r.1 r.2
  have hp : r240Powers q twoCount = V := by
    change r240Powers q (s TreeN.one) = _
    rw [r240_power_succ,r240_power_one]
    rfl
  change localResponse p c (localResponse p c (point p c r)) =
    point p c (r173RotationMul (r240Powers q twoCount) r) at h
  rwa [hp] at h

theorem overlap_changes (p : N) (c : Child (r248Arity reference)) :
    B p (point p c V₂) (point p c r173RotationOne) <
      B p (point p c r173RotationOne) (point p c V) := by
  unfold point r173RotationOne
  rw [ff_foil_adjacent_chart_pair,ff_foil_adjacent_chart_pair,mul_one,mul_zero,add_zero,
    one_mul,zero_mul,add_zero]
  exact overlap_strict

theorem no_fixed_pair_preserver (p : N) (c : Child (r248Arity reference)) (T : H p → H p)
    (preserves : ∀ x y, B p (T x) (T y) = B p x y)
    (h₀ : T (point p c r173RotationOne) = point p c V₂)
    (h₁ : T (point p c V) = point p c r173RotationOne) : False := by
  have h := preserves (point p c r173RotationOne) (point p c V)
  rw [h₀,h₁] at h
  exact TreeR.not_lt_of_le (by rw [h]; exact TreeR.le_refl _) (overlap_changes p c)

theorem word_preserves_pair (p : N) (cuts : List OmegaHaarAnchorIndex) (x y : H p) :
    B p (p3psWord p cuts x) (p3psWord p cuts y) = B p x y := by
  induction cuts generalizing x y with
  | nil => rfl
  | cons c cs ih =>
      change B p (p3psWord p cs (omegaHaarCompletion_reflection p c x))
        (p3psWord p cs (omegaHaarCompletion_reflection p c y)) = _
      rw [ih,omegaHaarCompletion_reflection_pair]

theorem no_fixed_primitive_word (p : N) (c : Child (r248Arity reference))
    (cuts : List OmegaHaarAnchorIndex)
    (h₀ : p3psWord p cuts (point p c r173RotationOne) = point p c V₂)
    (h₁ : p3psWord p cuts (point p c V) = point p c r173RotationOne) : False :=
  no_fixed_pair_preserver p c (p3psWord p cuts) (word_preserves_pair p cuts) h₀ h₁


def separation (p : N) (x y : H p) : F :=
  omegaHaarCompletion_energy p (omegaHaarCompletion_difference p x y)

theorem separation_on_units (p : N) (x y : H p) (hx : B p x x = 𝟙) (hy : B p y y = 𝟙) :
    separation p x y = (𝟙+𝟙)+ -(B p x y+B p x y) := by
  unfold separation
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    hx,hy,omegaHaarCompletion_pair_comm p y x,neg_add,neg_neg,neg_add]
  simp only [add_assoc,add_comm,add_left_comm]

theorem point_unit (p : N) (c : Child (r248Arity reference)) (r : r173RotationCoord)
    (h : r173RotationUnit r) : B p (point p c r) (point p c r) = 𝟙 := by
  unfold point
  rw [ff_foil_adjacent_chart_pair]
  exact h

theorem separation_increases (p : N) (c : Child (r248Arity reference)) :
    separation p (point p c r173RotationOne) (point p c V) <
      separation p (point p c V₂) (point p c r173RotationOne) := by
  have hw := point_unit p c r173RotationOne r173Rotation_one_unit
  have ha := point_unit p c V V_unit
  have hb := point_unit p c V₂ (r173Rotation_mul_unit V V V_unit V_unit)
  rw [separation_on_units p _ _ hw ha,separation_on_units p _ _ hb hw]
  let l := B p (point p c V₂) (point p c r173RotationOne)
  let r := B p (point p c r173RotationOne) (point p c V)
  have hlr : l < r := overlap_changes p c
  have hsum : l+l < r+r := TreeR.lt_trans (TreeR.add_lt_add_right l hlr)
    (by rw [add_comm r l]; exact TreeR.add_lt_add_right r hlr)
  have hneg : -(r+r) < -(l+l) := by
    change RPos (-(l+l) + -(-(r+r)))
    rw [neg_neg,add_comm]
    exact hsum
  change (𝟙+𝟙)+ -(r+r) < (𝟙+𝟙)+ -(l+l)
  rw [add_comm (𝟙+𝟙 : F),add_comm (𝟙+𝟙 : F)]
  exact TreeR.add_lt_add_right _ hneg

theorem no_fixed_distance_preserver (p : N) (c : Child (r248Arity reference)) (T : H p → H p)
    (preserves : ∀ x y, separation p (T x) (T y) = separation p x y)
    (h₀ : T (point p c r173RotationOne) = point p c V₂)
    (h₁ : T (point p c V) = point p c r173RotationOne) : False := by
  have hp := preserves (point p c r173RotationOne) (point p c V)
  rw [h₀,h₁] at hp
  exact TreeR.not_lt_of_le (by rw [hp]; exact TreeR.le_refl _) (separation_increases p c)

end LocalStar.Rootless.ChordDriverIsometry
