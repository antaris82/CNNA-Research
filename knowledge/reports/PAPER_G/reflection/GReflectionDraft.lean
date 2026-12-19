import Phase3_0212.CL104Outlet
import Phase3_0212.C109Clock

open CSR CRing TField TreeR
namespace LocalStar.Rootless.GReflection
open PolyId

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "x₀" => PE.var TreeN.zero
local notation "x₁" => PE.var (TreeN.succ TreeN.zero)

def evaluate (f : TreeN → F) : List (TreeN × F) → F
  | [] => 𝟘
  | (n,w) :: L => w * f n + evaluate f L

def reflected (K : TreeN → F) (L : List (TreeN × F)) : F :=
    evaluate (fun m => evaluate (fun n => K (m+n)) L) L

def positive (K : TreeN → F) : Prop :=
    ∀ L, 𝟘 ≤ reflected K L

theorem evaluate_add (f g : TreeN → F) (L : List (TreeN × F)) :
    evaluate (fun n => f n + g n) L = evaluate f L + evaluate g L := by
    induction L with
    | nil => exact (zero_add _).symm
    | cons h L ih =>
        obtain ⟨n,w⟩ := h
        simp only [evaluate, ih, left_distrib]
        rw [add_add_add_comm]

theorem evaluate_mul (u : F) (f : TreeN → F) (L : List (TreeN × F)) :
    evaluate (fun n => u * f n) L = u * evaluate f L := by
    induction L with
    | nil => exact (mul_zero _).symm
    | cons h L ih =>
        obtain ⟨n,w⟩ := h
        simp only [evaluate, ih, left_distrib]
        rw [mul_left_comm w]

theorem evaluate_neg (f : TreeN → F) (L : List (TreeN × F)) :
    evaluate (fun n => -f n) L = -evaluate f L := by
    induction L with
    | nil => exact neg_zero.symm
    | cons h L ih =>
        obtain ⟨n,w⟩ := h
        simp only [evaluate, ih, neg_add, mul_neg]

theorem evaluate_square (f : TreeN → F) (L : List (TreeN × F)) :
    evaluate (fun m => evaluate (fun n => f m * f n) L) L =
      evaluate f L * evaluate f L := by
    have h : (fun m => evaluate (fun n => f m * f n) L) =
        (fun m => evaluate f L * f m) := by
        funext m
        rw [evaluate_mul, mul_comm]
    rw [h, evaluate_mul]

theorem reflected_linear (K J : TreeN → F) (u v : F) (L : List (TreeN × F)) :
    reflected (fun n => u * K n + v * J n) L =
      u * reflected K L + v * reflected J L := by
    unfold reflected
    simp only [evaluate_add, evaluate_mul]

def step (p : N) (b : TreeN) (c : Child (r248Arity b)) : H p → H p :=
    omegaHaarCompletion_responseIterate p (r249Base p b)
      (r249Deep p b (s b) [c]) cl104Two

def foil (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) : F :=
    (ffFoilAdjacentRead p b c
      (UnaryPath.iterate (step p b c) n (ffFoilAdjacentChart p b c 𝟙 𝟘))).1

def phase (b : TreeN) := r240Powers (cl104A b, cl104Beta b)

theorem orbit (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    UnaryPath.iterate (step p b c) n (ffFoilAdjacentChart p b c 𝟙 𝟘) =
      ffFoilAdjacentChart p b c (phase b n).1 (phase b n).2 := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change step p b c (UnaryPath.iterate (step p b c) n _) = _
        rw [ih]
        exact cl104_two_tick_chart p b c _ _

theorem foil_phase (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    foil p b c n = (phase b n).1 := by
    unfold foil
    rw [orbit, ff_foil_adjacent_read_chart]

theorem phase_add (b m n : TreeN) :
    phase b (m+n) = r173RotationMul (phase b m) (phase b n) := by
    induction m with
    | nil =>
        change phase b n = r173RotationMul r173RotationOne (phase b n)
        rw [r173Rotation_mul_comm, r173Rotation_mul_one]
    | cons h m ih =>
        cases h
        change r173RotationMul (cl104A b,cl104Beta b) (phase b (m+n)) =
          r173RotationMul (r173RotationMul (cl104A b,cl104Beta b) (phase b m)) (phase b n)
        rw [ih, r173Rotation_mul_assoc]

theorem foil_form (p : N) (b : TreeN) (c : Child (r248Arity b)) (L : List (TreeN × F)) :
    reflected (foil p b c) L =
      evaluate (fun n => (phase b n).1) L * evaluate (fun n => (phase b n).1) L +
        -(evaluate (fun n => (phase b n).2) L * evaluate (fun n => (phase b n).2) L) := by
    unfold reflected
    simp only [foil_phase, phase_add, r173RotationMul, evaluate_add, evaluate_neg]
    rw [evaluate_square (fun n => (phase b n).1), evaluate_square (fun n => (phase b n).2)]

def outlet (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity)) (b n : TreeN) : F :=
    B p (cl104U p g k) (cl104Orbit p g k b n (cl104U p g k))

theorem power_add (a : F) (m n : TreeN) :
    cl104Pow a (m + n) = cl104Pow a m * cl104Pow a n := by
    induction m with
    | nil => exact (one_mul _).symm
    | cons h m ih =>
        cases h
        change a * cl104Pow a (m + n) = (a * cl104Pow a m) * cl104Pow a n
        rw [ih, mul_assoc]

variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx)

include hko hki in
theorem outlet_form (b : TreeN) (L : List (TreeN × F)) :
    reflected (outlet p g k b) L =
      evaluate (cl104Pow (cl104A b)) L * evaluate (cl104Pow (cl104A b)) L := by
    unfold reflected outlet
    simp only [cl104_autocorr_fwd p g k hko hki, power_add]
    exact evaluate_square _ _

include hko hki in
theorem outlet_positive (b : TreeN) : positive (outlet p g k b) := by
    intro L
    rw [outlet_form p g k hko hki]
    exact c109_mul_self_nonneg _

def test (a : F) : List (TreeN × F) :=
    [(TreeN.one,-((a+a)*a)), (cl104Two,(a+a)+a), (s cl104Two,-𝟙)]

theorem test_power (a : F) : evaluate (cl104Pow a) (test a) = 𝟘 := by
    change -((a+a)*a)*(a*𝟙) + (((a+a)+a)*(a*(a*𝟙)) + (-𝟙*(a*(a*(a*𝟙))) + 𝟘)) = 𝟘
    rw [add_zero, mul_one, neg_mul, neg_mul, one_mul, right_distrib (a+a) a, add_assoc ((a+a)*(a*a)),
      add_neg_cancel, add_zero, mul_assoc, neg_add_cancel]

theorem test_real (b : TreeN) :
    evaluate (fun n => (phase b n).1) (test (cl104A b)) = 𝟘 := by
    let a := cl104A b
    let d := cl104Beta b
    have h1 : phase b TreeN.one = (a,d) := r173Rotation_mul_one _
    have h2 : phase b cl104Two = r173RotationMul (a,d) (a,d) := by
        change r173RotationMul (a,d) (phase b TreeN.one) = _
        rw [h1]
    have h3 : phase b (s cl104Two) = r173RotationMul (a,d) (r173RotationMul (a,d) (a,d)) := by
        change r173RotationMul (a,d) (phase b cl104Two) = _
        rw [h2]
    simp only [test, evaluate, h1, h2, h3, r173RotationMul, add_zero]
    have hc : polyCheck (-((x₀+x₀)*x₀)*x₀ + (((x₀+x₀)+x₀)*(x₀*x₀ + -(x₁*x₁)) +
        -PE.one*(x₀*(x₀*x₀ + -(x₁*x₁)) + -(x₁*(x₁*x₀+x₀*x₁))))) PE.zero = true := by
        decide +kernel
    exact polyCheck_sound (ρ := lookup [a,d]) hc

theorem test_imag (b : TreeN) :
    evaluate (fun n => (phase b n).2) (test (cl104A b)) = cl104Beta b := by
    let a := cl104A b
    let d := cl104Beta b
    have h1 : phase b TreeN.one = (a,d) := r173Rotation_mul_one _
    have h2 : phase b cl104Two = r173RotationMul (a,d) (a,d) := by
        change r173RotationMul (a,d) (phase b TreeN.one) = _
        rw [h1]
    have h3 : phase b (s cl104Two) = r173RotationMul (a,d) (r173RotationMul (a,d) (a,d)) := by
        change r173RotationMul (a,d) (phase b cl104Two) = _
        rw [h2]
    simp only [test, evaluate, h1, h2, h3, r173RotationMul, add_zero]
    have hc : polyCheck (-((x₀+x₀)*x₀)*x₁ + (((x₀+x₀)+x₀)*(x₁*x₀+x₀*x₁) +
        -PE.one*(x₁*(x₀*x₀ + -(x₁*x₁)) + x₀*(x₁*x₀+x₀*x₁)))) (x₁*(x₁*x₁+x₀*x₀)) = true := by
        decide +kernel
    exact (polyCheck_sound (ρ := lookup [a,d]) hc).trans
      (show d * (d*d+a*a) = d from by rw [cl104_beta_sq, mul_one])

theorem foil_witness (b : TreeN) (c : Child (r248Arity b)) :
    reflected (foil p b c) (test (cl104A b)) = -ofQ (cl104BetaSqQ b) := by
    rw [foil_form, test_real, test_imag, mul_zero, zero_add, cl104_beta_sq_rational]

theorem deficit_positive (b : TreeN) : (𝟘 : F) < ofQ (cl104BetaSqQ b) := by
    rw [← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)

theorem foil_failure (b : TreeN) (c : Child (r248Arity b)) :
    ¬ positive (foil p b c) := by
    intro h
    have hw := h (test (cl104A b))
    rw [foil_witness] at hw
    have hn := TreeR.add_lt_add_right (-ofQ (cl104BetaSqQ b)) (deficit_positive b)
    rw [zero_add, add_neg_cancel] at hn
    exact TreeR.not_lt_of_le hw hn

include hko hki in
theorem mixture_witness (b : TreeN) (c : Child (r248Arity b)) (u v : F) :
    reflected (fun n => u * foil p b c n + v * outlet p g k b n) (test (cl104A b)) =
      -(u * ofQ (cl104BetaSqQ b)) := by
    rw [reflected_linear, foil_witness, outlet_form p g k hko hki, test_power, mul_zero,
      mul_zero, add_zero, mul_neg]

include hko hki in
theorem mixture_failure (b : TreeN) (c : Child (r248Arity b)) (u v : F) (hu : 𝟘 < u) :
    ¬ positive (fun n => u * foil p b c n + v * outlet p g k b n) := by
    intro h
    have hw := h (test (cl104A b))
    rw [mixture_witness p g k hko hki] at hw
    have hn := TreeR.add_lt_add_right (-(u * ofQ (cl104BetaSqQ b))) (TreeR.mul_pos hu (deficit_positive b))
    rw [zero_add, add_neg_cancel] at hn
    exact TreeR.not_lt_of_le hw hn

theorem foil_autocorrelation (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    foil p b c n = B p (ffFoilAdjacentChart p b c 𝟙 𝟘)
      (UnaryPath.iterate (step p b c) n (ffFoilAdjacentChart p b c 𝟙 𝟘)) := by
    rw [foil_phase, orbit, ff_foil_adjacent_chart_pair, one_mul, zero_mul, add_zero]

def differenceTest (a : F) : List (TreeN × F) → List (TreeN × F)
  | [] => []
  | (n,w) :: L => (s n,w) :: (n,-a*w) :: differenceTest a L

theorem difference_form (a : F) (f : TreeN → F) (L : List (TreeN × F)) :
    evaluate f (differenceTest a L) =
      evaluate (fun n => f (s n)) L + -(a * evaluate f L) := by
    induction L with
    | nil => simp only [evaluate, differenceTest, mul_zero, neg_zero, add_zero]
    | cons h L ih =>
        obtain ⟨n,w⟩ := h
        simp only [differenceTest, evaluate, ih, left_distrib, neg_add, neg_mul, mul_assoc]
        rw [add_assoc, add_left_comm (-(a * (w * f n)))]

theorem difference_power (a : F) (L : List (TreeN × F)) :
    evaluate (cl104Pow a) (differenceTest a L) = 𝟘 := by
    rw [difference_form]
    simp only [cl104_pow_succ, evaluate_mul, add_neg_cancel]

theorem difference_real (b : TreeN) :
    evaluate (fun n => (phase b n).1) (differenceTest (cl104A b) (test (cl104A b))) =
      -(cl104Beta b * cl104Beta b) := by
    rw [difference_form, test_real, mul_zero, neg_zero, add_zero]
    change evaluate (fun n => cl104A b * (phase b n).1 + -(cl104Beta b * (phase b n).2))
      (test (cl104A b)) = _
    rw [evaluate_add, evaluate_neg, evaluate_mul, evaluate_mul, test_real, test_imag, mul_zero, zero_add]

theorem difference_imag (b : TreeN) :
    evaluate (fun n => (phase b n).2) (differenceTest (cl104A b) (test (cl104A b))) = 𝟘 := by
    rw [difference_form, test_imag]
    change evaluate (fun n => cl104Beta b * (phase b n).1 + cl104A b * (phase b n).2)
      (test (cl104A b)) + _ = _
    rw [evaluate_add, evaluate_mul, evaluate_mul, test_real, test_imag, mul_zero, zero_add, add_neg_cancel]

include hko hki in
theorem difference_witness (b : TreeN) (c : Child (r248Arity b)) (u v : F) :
    reflected (fun n => u * foil p b c n + v * outlet p g k b n)
      (differenceTest (cl104A b) (test (cl104A b))) =
      u * (ofQ (cl104BetaSqQ b) * ofQ (cl104BetaSqQ b)) := by
    rw [reflected_linear, outlet_form p g k hko hki, difference_power, mul_zero, mul_zero, add_zero,
      foil_form, difference_real, difference_imag, mul_zero, neg_zero, add_zero, neg_mul, mul_neg (cl104Beta b * cl104Beta b),
      neg_neg, cl104_beta_sq_rational]

include hko hki in
theorem mixture_iff (b : TreeN) (c : Child (r248Arity b)) (u v : F) :
    positive (fun n => u * foil p b c n + v * outlet p g k b n) ↔ u = 𝟘 ∧ 𝟘 ≤ v := by
    constructor
    · intro h
      have hu : u = 𝟘 := by
          apply TreeR.le_antisymm
          · apply TreeR.le_of_not_lt
            intro hp
            exact mixture_failure p g k hko hki b c u v hp h
          · apply TreeR.le_of_not_lt
            intro hn
            have hw := h (differenceTest (cl104A b) (test (cl104A b)))
            rw [difference_witness p g k hko hki, mul_comm] at hw
            have hq := deficit_positive b
            have hlt := TreeR.mul_lt_mul_of_pos_left (TreeR.mul_pos hq hq) hn
            rw [mul_zero] at hlt
            exact TreeR.not_lt_of_le hw hlt
      refine ⟨hu, ?_⟩
      have hv := h [(o,𝟙)]
      rw [reflected_linear, hu, zero_mul, zero_add, outlet_form p g k hko hki] at hv
      simp only [evaluate, cl104_pow_zero, add_zero, mul_one] at hv
      exact hv
    · rintro ⟨hu,hv⟩ L
      rw [reflected_linear, hu, zero_mul, zero_add]
      exact c109_mul_nonneg hv (outlet_positive p g k hko hki b L)

theorem coefficient_nonnegative (b : TreeN) : (𝟘 : F) ≤ cl104A b := by
    have hc : cl104C b = ofQ (c109FirstCoord b) := c109_coord_first b
    have he : ofQ (c109C b) = cl104A b := by
        unfold c109C cl104A
        rw [ofQ_add, ofQ_mul, ofQ_add, ofQ_neg, ofQ_one, ← hc, right_distrib, ← cl104_unit,
          neg_add, add_assoc, ← add_assoc (cl104C b * cl104C b) (-(cl104C b * cl104C b)),
          add_neg_cancel, zero_add]
    rw [← he, ← ofQ_zero]
    exact ofQ_le_ofQ (c109_rational_bounds b).1

theorem power_nonnegative (b n : TreeN) : (𝟘 : F) ≤ cl104Pow (cl104A b) n := by
    induction n with
    | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
    | cons h n ih => exact c109_mul_nonneg (coefficient_nonnegative b) ih

include hko hki in
theorem shifted_outlet_positive (b d : TreeN) : positive (fun n => outlet p g k b (d+n)) := by
    intro L
    have he : (fun n => outlet p g k b (d+n)) =
        (fun n => cl104Pow (cl104A b) d * outlet p g k b n) := by
        funext n
        unfold outlet
        rw [cl104_autocorr_fwd p g k hko hki, cl104_autocorr_fwd p g k hko hki, power_add]
    rw [he]
    unfold reflected
    simp only [evaluate_mul]
    exact c109_mul_nonneg (power_nonnegative b d) (outlet_positive p g k hko hki b L)

def lag : TreeN → TreeN → TreeN
  | [], n => n
  | m :: l, [] => m :: l
  | _ :: l, _ :: r => lag l r

def toeplitzPositive (K : TreeN → F) : Prop :=
    ∀ L, 𝟘 ≤ evaluate (fun m => evaluate (fun n => K (lag m n)) L) L

def vectorSum (x : TreeN → H p) : List (TreeN × F) → H p
  | [] => omegaHaarCompletion_zero p
  | (n,w) :: L => omegaHaarCompletion_add p (omegaHaarCompletion_scale p w (x n)) (vectorSum x L)

theorem sum_right (x : TreeN → H p) (L : List (TreeN × F)) (z : H p) :
    evaluate (fun n => B p z (x n)) L = B p z (vectorSum p x L) := by
    induction L with
    | nil => exact (omegaHaarCompletion_pair_zero_right p _).symm
    | cons h L ih =>
        obtain ⟨n,w⟩ := h
        rw [evaluate, vectorSum, omegaHaarCompletion_pair_add_right,
          omegaHaarCompletion_pair_scale_right, ih]

theorem sum_left (x : TreeN → H p) (L : List (TreeN × F)) (z : H p) :
    evaluate (fun n => B p (x n) z) L = B p (vectorSum p x L) z := by
    induction L with
    | nil => exact (omegaHaarCompletion_pair_zero_left p _).symm
    | cons h L ih =>
        obtain ⟨n,w⟩ := h
        rw [evaluate, vectorSum, omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_pair_scale_left, ih]

theorem lag_pair (T : H p → H p) (hT : ∀ x y, B p (T x) (T y) = B p x y)
    (u : H p) (m n : TreeN) :
    B p u (UnaryPath.iterate T (lag m n) u) =
      B p (UnaryPath.iterate T m u) (UnaryPath.iterate T n u) := by
    induction m generalizing n with
    | nil => rfl
    | cons e m ih =>
        cases n with
        | nil => exact omegaHaarCompletion_pair_comm _ _ _
        | cons d n =>
            change B p u (UnaryPath.iterate T (lag m n) u) =
              B p (T (UnaryPath.iterate T m u)) (T (UnaryPath.iterate T n u))
            rw [hT, ih]

theorem toeplitz (T : H p → H p) (hT : ∀ x y, B p (T x) (T y) = B p x y)
    (u : H p) : toeplitzPositive (fun n => B p u (UnaryPath.iterate T n u)) := by
    intro L
    simp only [lag_pair p T hT, sum_right, sum_left]
    exact omegaHaarCompletion_pair_nonneg _ _

theorem foil_toeplitz (b : TreeN) (c : Child (r248Arity b)) : toeplitzPositive (foil p b c) := by
    have he := funext (foil_autocorrelation p b c)
    rw [he]
    exact toeplitz p (step p b c) (omegaHaarCompletion_responseIterate_pair p _ _ _) _

include hko in
theorem outlet_toeplitz (b : TreeN) : toeplitzPositive (outlet p g k b) :=
    toeplitz p (ewBridgeOutletStep p g k b) (cl104_step_pair p g k hko b) (cl104U p g k)

end LocalStar.Rootless.GReflection
