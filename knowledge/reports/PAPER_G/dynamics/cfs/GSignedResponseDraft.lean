import Phase3_0201.FoilO6LieContraction
import Phase3_0212.CL104TwoTick
import Phase3_0212.C109Clock

open CSR CRing TField TreeR
namespace LocalStar.Rootless.GSigned
open PolyId

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reflection
local notation "U" => ffFoilAdjacentChart
local notation "C" => cl104C
local notation "S" => cl104S
local notation "e" => (𝟙+𝟙)
local notation "x₀" => PE.var TreeN.zero
local notation "x₁" => PE.var TreeN.one
local notation "x₂" => PE.var cl104Two
local notation "j" => (PE.one+PE.one)

variable (p : N) (b : TreeN) (c : Child (r248Arity b))

def gap (b : TreeN) : F := ofQ (ffGapAdjacent b)

def deep (p : N) (b : TreeN) (c : Child (r248Arity b)) :=
    r249Deep p b (TreeN.succ b) [c]

theorem deep_reflect (x y : F) :
    R p (deep p b c) (U p b c x y) =
      U p b c (C b*x + -(S b*y)) (-(S b*x + C b*y)) := by
    have h := ff_foil_adjacent_actual_iterate p b c TreeN.one x y
    have hq : r240Powers (ffFoilAdjacentCoord b) TreeN.one = ffFoilAdjacentCoord b :=
      r173Rotation_mul_one _
    rw [hq] at h
    change R p (r249Base p b) (R p (deep p b c) (U p b c x y)) =
      U p b c (C b*x + -(S b*y)) (S b*x + C b*y) at h
    rw [← omegaHaarCompletion_reflection_involution p (r249Base p b) (R p (deep p b c) _),
      h]
    exact ff_o6_reflection_chart p b c _ _

def signed (p : N) (a : OmegaHaarAnchorIndex) (r : F) (z : H p) : H p :=
    omegaHaarCompletion_difference p (omegaHaarCompletion_scale p (𝟙+r) (R p a z))
      (omegaHaarCompletion_scale p (r + -𝟙) z)

theorem base_signed (r x y : F) :
    signed p (r249Base p b) r (U p b c x y) = U p b c (e*x) (-(e*r*y)) := by
    unfold signed
    rw [show R p (r249Base p b) (U p b c x y) = U p b c x (-y) from
      ff_o6_reflection_chart p b c x y, ff_o6_chart_scale, ff_o6_chart_scale, ff_o6_chart_difference]
    congr 1
    · have h : polyCheck ((PE.one+x₀)*x₁ + -((x₀ + -PE.one)*x₁)) (j*x₁) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [r,x]) h
    · have h : polyCheck ((PE.one+x₀)*(-x₁) + -((x₀ + -PE.one)*x₁)) (-(j*x₀*x₁)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [r,y]) h

def productRead (p : N) (b : TreeN) (c : Child (r248Arity b)) (r x y : F) : F × F :=
    ffFoilAdjacentRead p b c (signed p (r249Base p b) r (signed p (deep p b c) r (U p b c x y)))

theorem product_chart (r x y : F) :
    signed p (r249Base p b) r (signed p (deep p b c) r (U p b c x y)) =
      U p b c (e*((𝟙+r)*(C b*x + -(S b*y)) + -((r + -𝟙)*x)))
        (-(e*r*((𝟙+r)*(-(S b*x + C b*y)) + -((r + -𝟙)*y)))) := by
    unfold signed
    rw [deep_reflect, ff_o6_chart_scale, ff_o6_chart_scale, ff_o6_chart_difference]
    exact base_signed p b c _ _ _

theorem product_read (r x y : F) :
    productRead p b c r x y =
      (e*((𝟙+r)*(C b*x + -(S b*y)) + -((r + -𝟙)*x)),
        -(e*r*((𝟙+r)*(-(S b*x + C b*y)) + -((r + -𝟙)*y)))) := by
    unfold productRead
    rw [product_chart, ff_foil_adjacent_read_chart]

def trace (p : N) (b : TreeN) (c : Child (r248Arity b)) (r : F) :=
    (productRead p b c r 𝟙 𝟘).1 + (productRead p b c r 𝟘 𝟙).2

def det (p : N) (b : TreeN) (c : Child (r248Arity b)) (r : F) :=
    (productRead p b c r 𝟙 𝟘).1 * (productRead p b c r 𝟘 𝟙).2 +
      -((productRead p b c r 𝟘 𝟙).1 * (productRead p b c r 𝟙 𝟘).2)

def disc (p : N) (b : TreeN) (c : Child (r248Arity b)) (r : F) :=
    trace p b c r * trace p b c r + -((e*e) * det p b c r)

theorem trace_eq (r : F) :
    trace p b c r = e*e*((𝟙+r)*(𝟙+r)*gap b + -(e*r)) := by
    unfold trace
    rw [product_read, product_read, cl104_c_lambda]
    simp only [mul_zero, neg_zero, add_zero, zero_add, mul_one]
    have h : polyCheck (j*((PE.one+x₀)*(j*x₁ + -PE.one) + -(x₀ + -PE.one)) +
      -(j*x₀*((PE.one+x₀)*(-(j*x₁ + -PE.one)) + -(x₀ + -PE.one))))
      (j*j*((PE.one+x₀)*(PE.one+x₀)*x₁ + -(j*x₀))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [r,gap b]) h

theorem det_eq (r : F) : det p b c r = (e*e)*(e*e)*(r*r) := by
    unfold det
    rw [product_read, product_read]
    simp only [mul_zero, neg_zero, add_zero, zero_add, mul_one]
    have h : polyCheck
      ((j*((PE.one+x₀)*x₁ + -(x₀ + -PE.one)))*(-(j*x₀*((PE.one+x₀)*(-x₁) + -(x₀ + -PE.one)))) +
        -((j*((PE.one+x₀)*(-x₂)))*(-(j*x₀*((PE.one+x₀)*(-x₂))))))
      ((j*j)*(j*j)*(x₀*x₀) + (j*j)*x₀*(PE.one+x₀)*(PE.one+x₀)*(x₁*x₁+x₂*x₂ + -PE.one)) = true := by
      decide +kernel
    have hu := polyCheck_sound (ρ := lookup [r,C b,S b]) h
    change _ = (e*e)*(e*e)*(r*r) + (e*e)*r*(𝟙+r)*(𝟙+r)*(C b*C b+S b*S b + -𝟙) at hu
    rw [cl104_unit, add_neg_cancel, mul_zero, add_zero] at hu
    exact hu

theorem disc_eq (r : F) :
    disc p b c r =
      (e*e)*(e*e)*((𝟙+r)*(𝟙+r)*gap b)*((𝟙+r)*(𝟙+r)*gap b + -(e*e*r)) := by
    unfold disc
    rw [trace_eq, det_eq]
    have h : polyCheck
      (j*j*(x₁ + -(j*x₀))*(j*j*(x₁ + -(j*x₀))) + -((j*j)*((j*j)*(j*j)*(x₀*x₀))))
      ((j*j)*(j*j)*x₁*(x₁ + -(j*j*x₀))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [r,(𝟙+r)*(𝟙+r)*gap b]) h

theorem gap_pos : (𝟘 : F) < gap b := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (p3cy_adjacent_angle_strict b (Child.first (TreeN.zero_lt_succ _))).1

theorem gap_complement : (𝟘 : F) < 𝟙 + -gap b := by
    have h := TreeR.ofQ_lt_ofQ (p3cy_adjacent_angle_strict b (Child.first (TreeN.zero_lt_succ _))).2
    change gap b < ofQ 𝟙 at h
    rw [ofQ_one] at h
    have hc := TreeR.add_lt_add_right (-gap b) h
    rwa [add_neg_cancel] at hc

theorem two_pos : (𝟘 : F) < e := c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) TreeR.zero_lt_one

theorem gap_bound : (𝟘 : F) ≤ 𝟙 + -(e*e*gap b) := by
    let t := ofQ (c109T b)
    have ht : (𝟘 : F) ≤ t := by
        rw [← ofQ_zero]
        exact TreeR.le_of_lt (TreeR.ofQ_lt_ofQ (c109_t_pos b))
    have hu := TreeR.ofQ_le_ofQ (c109_one_sub_two_t b)
    rw [ofQ_zero, ofQ_add, ofQ_neg, ofQ_add, ofQ_one] at hu
    have h2 := TreeR.le_of_lt two_pos
    have h1 := TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))
    have hz : (𝟘 : F) ≤ (𝟙 + -(t+t))*(𝟙 + (t+t)) + e*e*t*t*t :=
      c109_add_nonneg (c109_mul_nonneg hu (c109_add_nonneg h1 (c109_add_nonneg ht ht)))
        (c109_mul_nonneg (c109_mul_nonneg (c109_mul_nonneg (c109_mul_nonneg h2 h2) ht) ht) ht)
    unfold gap
    rw [c109_lam_t, ofQ_mul, ofQ_mul, ofQ_add, ofQ_neg, ofQ_one]
    have h : polyCheck (PE.one + -(j*j*((x₀*x₀)*(PE.one + -x₀))))
        ((PE.one + -(x₀+x₀))*(PE.one + (x₀+x₀)) + j*j*x₀*x₀*x₀) = true := by decide +kernel
    have hi : 𝟙 + -(e*e*((t*t)*(𝟙 + -t))) = (𝟙 + -(t+t))*(𝟙 + (t+t)) + e*e*t*t*t :=
      polyCheck_sound (ρ := lookup [t]) h
    rw [hi]
    exact hz

theorem factor_pos (r : F) (hr : 𝟘 < r) :
    𝟘 < (e*e)*(e*e)*((𝟙+r)*(𝟙+r)*gap b) := by
    have h1 := c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) hr
    have h2 := TreeR.mul_pos two_pos two_pos
    exact TreeR.mul_pos (TreeR.mul_pos h2 h2) (TreeR.mul_pos (TreeR.mul_pos h1 h1) (gap_pos b))

theorem first_negative : disc p b c (gap b) < 𝟘 := by
    rw [disc_eq]
    let t := gap b
    have h : polyCheck ((PE.one+x₀)*(PE.one+x₀)*x₀ + -(j*j*x₀))
      (-(x₀*(PE.one + -x₀)*((j+PE.one)+x₀))) = true := by decide +kernel
    have hi : (𝟙+t)*(𝟙+t)*t + -(e*e*t) = -(t*(𝟙 + -t)*((e+𝟙)+t)) :=
      polyCheck_sound (ρ := lookup [t]) h
    rw [hi, mul_neg]
    have h3 := c109_pos_add (TreeR.le_of_lt two_pos) (TreeR.zero_lt_one (K := QStar))
    have hp := TreeR.mul_pos (factor_pos b t (gap_pos b))
      (TreeR.mul_pos (TreeR.mul_pos (gap_pos b) (gap_complement b))
        (c109_pos_add (TreeR.le_of_lt h3) (gap_pos b)))
    rw [TreeR.lt_def, neg_neg, zero_add]
    rw [TreeR.lt_def, neg_zero, add_zero] at hp
    exact hp

theorem second_positive : 𝟘 < disc p b c (gap b * gap b) := by
    rw [disc_eq]
    let t := gap b
    have h : polyCheck ((PE.one+x₀*x₀)*(PE.one+x₀*x₀)*x₀ + -(j*j*(x₀*x₀)))
      (x₀*((PE.one + -(j*j*x₀)) + (x₀*x₀)*(j+x₀*x₀))) = true := by decide +kernel
    have hi : (𝟙+t*t)*(𝟙+t*t)*t + -(e*e*(t*t)) = t*((𝟙 + -(e*e*t)) + (t*t)*(e+t*t)) :=
      polyCheck_sound (ρ := lookup [t]) h
    have h2 := TreeR.mul_pos (gap_pos b) (gap_pos b)
    rw [hi]
    exact TreeR.mul_pos (factor_pos b _ h2) (TreeR.mul_pos (gap_pos b)
      (c109_pos_add (gap_bound b) (TreeR.mul_pos h2 (c109_pos_add (TreeR.le_of_lt two_pos) h2))))

theorem signed_symmetric (a : OmegaHaarAnchorIndex) (r : F) (z w : H p) :
    omegaHaarCompletion_pair p (signed p a r z) w =
      omegaHaarCompletion_pair p z (signed p a r w) := by
    unfold signed
    rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_reflection_selfAdjoint]

def round (p : N) (b : TreeN) (c : Child (r248Arity b)) (z : H p) : H p :=
    omegaHaarCompletion_reminimize p (r249Base p b)
      (omegaHaarCompletion_reminimize p (deep p b c) z)

theorem compression :
    let z := r249Eta p b [c]
    omegaHaarCompletion_pair p z (round p b c z) = gap b ∧
      omegaHaarCompletion_pair p z (round p b c (round p b c z)) = gap b * gap b := by
    have hu := p3cy_adjacent_angle_unit p b c
    rw [← omegaHaarCompletion_pair_self] at hu
    have he : round p b c (r249Eta p b [c]) =
        omegaHaarCompletion_scale p (gap b) (r249Eta p b [c]) :=
      omegaHaarAngleMode_product p _ _ _ _ (p3cy_adjacent_angle_mode p b c)
    have hs (r : F) (z : H p) :
        round p b c (omegaHaarCompletion_scale p r z) =
          omegaHaarCompletion_scale p r (round p b c z) := by
        unfold round
        rw [omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_reminimize_scale]
    dsimp only
    rw [he, hs, he, omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right, hu, mul_one]
    exact ⟨rfl,rfl⟩

def intertwines (p : N) (b : TreeN) (c : Child (r248Arity b)) (d : TreeN)
    (k : Child (r248Arity d)) (a f : OmegaHaarAnchorIndex) (r t : F) : Prop :=
    ∀ x y, ffFoilAdjacentTransport p b d c k (signed p a r (U p b c x y)) =
      signed p f t (ffFoilAdjacentTransport p b d c k (U p b c x y))

theorem transport_base_iff (d : TreeN) (k : Child (r248Arity d)) (r t : F) :
    intertwines p b c d k (r249Base p b) (r249Base p d) r t ↔ r=t := by
    constructor
    · intro h
      have hh := h 𝟘 𝟙
      rw [base_signed, ff_foil_adjacent_transport_chart, ff_foil_adjacent_transport_chart,
        base_signed, mul_one, mul_one] at hh
      have hi := congrArg (ffFoilAdjacentRead p d k) hh
      rw [ff_foil_adjacent_read_chart, ff_foil_adjacent_read_chart] at hi
      have hj := congrArg (fun q : F × F => c109Half * (-q.2)) hi
      change c109Half * (- -(e*r)) = c109Half * (- -(e*t)) at hj
      have hk : c109Half*e = 𝟙 := by rw [left_distrib, mul_one, c109_half_double]
      rwa [neg_neg, neg_neg, ← mul_assoc, ← mul_assoc, hk, one_mul, one_mul] at hj
    · intro he x y
      rw [he, base_signed, ff_foil_adjacent_transport_chart, ff_foil_adjacent_transport_chart, base_signed]

theorem pair_transport_gap (d : TreeN) (k : Child (r248Arity d)) (r t : F) (hr : 𝟘 ≤ r)
    (hP : intertwines p b c d k (r249Base p b) (r249Base p d) r t)
    (hQ : intertwines p b c d k (deep p b c) (deep p d k) r t) : gap b = gap d := by
    have he := (transport_base_iff p b c d k r t).mp hP
    subst t
    have hh := hQ 𝟙 𝟘
    unfold signed at hh
    rw [ff_foil_adjacent_transport_chart, deep_reflect, deep_reflect, ff_o6_chart_scale,
      ff_o6_chart_scale, ff_o6_chart_difference, ff_foil_adjacent_transport_chart,
      ff_o6_chart_scale, ff_o6_chart_scale, ff_o6_chart_difference] at hh
    have hi := congrArg (ffFoilAdjacentRead p d k) hh
    rw [ff_foil_adjacent_read_chart, ff_foil_adjacent_read_chart] at hi
    have hj := congrArg Prod.fst hi
    simp only [mul_zero, mul_one, neg_zero, add_zero, cl104_c_lambda] at hj
    have hc := CRing.add_right_cancel hj
    rw [left_distrib, left_distrib, ← mul_assoc, ← mul_assoc] at hc
    have hf := CRing.add_right_cancel hc
    have hg : (𝟘 : F) < (𝟙+r)*e := by
        rw [add_comm]
        exact TreeR.mul_pos (c109_pos_add hr TreeR.zero_lt_one) two_pos
    apply TreeR.le_antisymm
    · apply TreeR.le_of_not_lt
      intro hx
      have hh' := TreeR.mul_lt_mul_of_pos_left hg hx
      unfold gap at hh'
      rw [hf] at hh'
      exact TreeR.lt_irrefl _ hh'
    · apply TreeR.le_of_not_lt
      intro hx
      have hh' := TreeR.mul_lt_mul_of_pos_left hg hx
      unfold gap at hh'
      rw [hf] at hh'
      exact TreeR.lt_irrefl _ hh'

theorem transport_obstruction (r : F) (hr : 𝟘 ≤ r) :
    ∃ (d : TreeN) (k : Child (r248Arity d)), gap d < gap b ∧
      ∀ t : F, ¬ (intertwines p b c d k (r249Base p b) (r249Base p d) r t ∧
        intertwines p b c d k (deep p b c) (deep p d k) r t) := by
    obtain ⟨d,_,hd⟩ := ff_gap_adjacent_arbitrarily_small (ffGapAdjacent b)
      (p3cy_adjacent_angle_strict b c).1
    let k : Child (r248Arity d) := Child.first (TreeN.zero_lt_succ _)
    have hm : gap d < gap b := TreeR.ofQ_lt_ofQ hd
    refine ⟨d,k,hm,?_⟩
    rintro t ⟨hP,hQ⟩
    rw [pair_transport_gap p b c d k r t hr hP hQ] at hm
    exact TreeR.lt_irrefl _ hm

theorem raw_signed (a : OmegaHaarAnchorIndex) (z : H p) :
    signed p a 𝟙 z = omegaHaarCompletion_scale p e (R p a z) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold signed
    rw [add_neg_cancel, omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right, zero_mul,
      neg_zero, add_zero]

theorem raw_negative : disc p b c 𝟙 < 𝟘 := by
    have hu := TreeR.mul_pos (factor_pos b _ (TreeR.zero_lt_one (K := QStar)))
      (TreeR.mul_pos (TreeR.mul_pos two_pos two_pos) (gap_complement b))
    have hi : e*e*gap b + -(e*e*𝟙) = -(e*e*(𝟙 + -gap b)) := by
        rw [left_distrib (e*e) 𝟙 (-gap b), mul_neg, neg_add, neg_neg, add_comm]
    rw [disc_eq, hi, mul_neg, TreeR.lt_def, neg_neg, zero_add]
    rw [TreeR.lt_def, neg_zero, add_zero] at hu
    exact hu

theorem triple_trace_zero (a d f : F) :
    let read := fun x y => ffFoilAdjacentRead p b c (ffO6LinearTriple p b c a d f (U p b c x y))
    (read 𝟙 𝟘).1 + (read 𝟘 𝟙).2 = 𝟘 := by
    dsimp only
    rw [ff_o6_linear_triple_chart, ff_o6_linear_triple_chart, ff_foil_adjacent_read_chart,
      ff_foil_adjacent_read_chart]
    simp only [mul_zero, mul_one, add_zero, zero_add, add_neg_cancel]

end LocalStar.Rootless.GSigned
