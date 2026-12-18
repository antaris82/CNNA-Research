import Phase3_0215.CL113Update
-- CL-113 (claim 544f92715d2d47be9fdd55112f6c1260): accepted candidate file candidates/CL-113/544f92715d2d47be9fdd55112f6c1260/CL113Inverse.lean, body verbatim; integrated as native module Phase3_0215.CL113Inverse; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def gf113Act (K : V → V → QStar) (B : List V) (q : V → QStar) (x : V) : QStar :=
    sumL B (fun y => K x y * q y)

def gf113Dot (B : List V) (u v : V → QStar) : QStar :=
    sumL B (fun x => u x * v x)

theorem gf113_weighted_action (a : V) (e : E) (r : QStar) (B : List V)
    (q : V → QStar) (x : V) :
    gf113Act (gf113WeightedGreen a e r) B q x =
        gf113Act (omegaGreenUnitColumn a) B q x +
            (r + -𝟙) * (gf113Chi a e x * gf113Dot B (gf113Chi a e) q) := by
    unfold gf113Act gf113Dot
    rw [← mul_assoc, ← sumL_mul_left, ← sumL_add]
    apply sumL_congr
    intro y _
    rw [gf113_rank_one, right_distrib, mul_assoc (r + -𝟙), mul_assoc,
        mul_assoc (r + -𝟙)]

theorem gf113_fixed_green_superposition (a : V) (B : List V) (q s : V → QStar)
    (c : QStar) (x : V) :
    gf113Act (omegaGreenUnitColumn a) B (fun y => q y + c*s y) x =
        gf113Act (omegaGreenUnitColumn a) B q x +
            c * gf113Act (omegaGreenUnitColumn a) B s x := by
    unfold gf113Act
    rw [← sumL_mul_left, ← sumL_add]
    apply sumL_congr
    intro y _
    rw [left_distrib, ← mul_assoc, mul_comm (omegaGreenUnitColumn a x y) c, mul_assoc]

theorem gf113_fixed_source_dtn_columns (a : V) (B : List V) (ha : InL a B)
    (hB : NodupL B) (t : V) (ht : InL t B) (hat : a ≠ t)
    (w : V) (hwa : w ≠ a) :
    sumL B (fun v => omegaGreenUnitColumn a t v * omegaFiniteDtNMatrix a B ha v w) =
        omegaTerminalImpulse t w :=
    r190DtN_green_column_action a t B ha hB ht hat w hwa

private theorem gf113_fixed_green_superposition_dot (B : List V) (g v u : V → QStar)
    (c : QStar) :
    gf113Dot B g (fun y => v y + c*u y) =
        gf113Dot B g v + c*gf113Dot B g u := by
    unfold gf113Dot
    rw [← sumL_mul_left, ← sumL_add]
    apply sumL_congr
    intro y _
    rw [left_distrib, ← mul_assoc, mul_comm (g y) c, mul_assoc]

private theorem gf113_cancel_scalar (d z l k : QStar)
    (hd : (𝟙 + d*z)*k = d*l) : d*(l + -(k*z)) = k := by
    rw [right_distrib, one_mul, mul_assoc, mul_comm z k, ← mul_assoc d k z] at hd
    rw [left_distrib, mul_neg, ← mul_assoc, ← hd, add_assoc, add_neg_cancel, add_zero]

theorem gf113_inverse_solution (a : V) (e : E) (r : QStar) (B : List V)
    (u v f : V → QStar)
    (hu : ∀ x, InL x B → gf113Act (omegaGreenUnitColumn a) B u x = gf113Chi a e x)
    (hv : ∀ x, InL x B → gf113Act (omegaGreenUnitColumn a) B v x = f x)
    (hn : 𝟙 + (r + -𝟙)*gf113Dot B (gf113Chi a e) u ≠ 𝟘) :
    let k := inv (𝟙 + (r + -𝟙)*gf113Dot B (gf113Chi a e) u) *
        ((r + -𝟙)*gf113Dot B (gf113Chi a e) v)
    ∀ x, InL x B →
        gf113Act (gf113WeightedGreen a e r) B (fun y => v y + -(k * u y)) x = f x := by
    dsimp only
    let d := r + -𝟙
    let z := gf113Dot B (gf113Chi a e) u
    let l := gf113Dot B (gf113Chi a e) v
    let k := inv (𝟙 + d*z) * (d*l)
    have hk : (𝟙+d*z)*k = d*l := by
        change (𝟙+d*z) * (inv (𝟙+d*z)*(d*l)) = _
        rw [← mul_assoc, LocalStar.mul_inv_self hn, one_mul]
    intro x hx
    change gf113Act (gf113WeightedGreen a e r) B (fun y => v y + -(k * u y)) x = f x
    have hc : (fun y => v y + -(k * u y)) = (fun y => v y + (-k) * u y) := by
        funext y
        rw [neg_mul]
    rw [gf113_weighted_action, hc, gf113_fixed_green_superposition, hv x hx, hu x hx]
    have hdot : gf113Dot B (gf113Chi a e) (fun y => v y + -k * u y) = l + -(k*z) := by
        rw [gf113_fixed_green_superposition_dot]
        change l + (-k)*z = l + -(k*z)
        rw [neg_mul]
    rw [hdot]
    change f x + -k * gf113Chi a e x + d * (gf113Chi a e x * (l + -(k*z))) = f x
    rw [mul_comm (gf113Chi a e x) (l + -(k*z)), ← mul_assoc d,
        gf113_cancel_scalar d z l k hk, neg_mul, add_assoc, neg_add_cancel, add_zero]

private theorem gf113_denominator_poly (r z : QStar) :
    𝟙 + (r + -𝟙)*z = r + (𝟙 + -r)*(𝟙 + -z) := by
    let a := PE.var TreeN.zero
    let b := PE.var (TreeN.succ TreeN.zero)
    have hc : polyCheck (PE.one+(a + -PE.one)*b) (a+(PE.one + -a)*(PE.one + -b)) = true := by
        decide +kernel
    exact polyCheck_sound (ρ := lookup [r,z]) hc

theorem gf113_denominator_positive (r z : QStar) (hr : 𝟘 < r) (hz : 𝟘 ≤ z) (hz1 : z ≤ 𝟙) :
    𝟘 < 𝟙 + (r + -𝟙)*z := by
    cases TOField.le_or_lt r (𝟙 : QStar) with
    | inl h =>
        rw [gf113_denominator_poly]
        have hprod := TOField.mul_nonneg (TOField.sub_nonneg_of_le h) (TOField.sub_nonneg_of_le hz1)
        have hsum := TOField.add_lt_add_of_lt_of_le hr hprod
        rw [zero_add] at hsum
        exact hsum
    | inr h =>
        have hprod := TOField.mul_nonneg (TOField.sub_nonneg_of_le (TOField.le_of_lt h)) hz
        have hsum := TOField.add_lt_add_of_lt_of_le (TOField.zero_lt_one (K := QStar)) hprod
        rw [zero_add] at hsum
        exact hsum

theorem gf113_leverage_bound (z : QStar) (h : 𝟘 ≤ z + -(z*z)) : 𝟘 ≤ z ∧ z ≤ 𝟙 := by
    have hz := TOField.le_trans (mul_self_nonneg z) (TOField.le_of_sub_nonneg h)
    refine ⟨hz, ?_⟩
    apply TOField.le_of_not_lt
    intro hlt
    have hi := TOField.mul_pos (TOField.lt_trans (TOField.zero_lt_one (K := QStar)) hlt)
        (show 𝟘 < z + -𝟙 from by
          have hh := TOField.add_lt_add_right (-𝟙 : QStar) hlt
          rw [add_neg_cancel] at hh
          exact hh)
    rw [left_distrib, mul_neg, mul_one] at hi
    have hh := TOField.add_lt_add_right z hi
    rw [zero_add, add_assoc, neg_add_cancel, add_zero] at hh
    exact TOField.not_lt_of_le (TOField.le_of_sub_nonneg h) hh

theorem gf113_terminal_denominator (r z : QStar) (hr : 𝟘 < r)
    (h : 𝟘 ≤ z + -(z*z)) : 𝟘 < 𝟙 + (r + -𝟙)*z :=
    gf113_denominator_positive r z hr (gf113_leverage_bound z h).1 (gf113_leverage_bound z h).2

end LocalStar.Rootless
