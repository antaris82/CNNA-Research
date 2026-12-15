import Phase3_0200.FoilRegionalNative
-- CL-104 (claim 2eb3307c1aff44d09e56ac830512d75d): accepted candidate CL104TwoTick.lean, body verbatim; integrated as native module Phase3_0212.CL104TwoTick.

/-!
# CL-104 (Paper E, EW-RG6), part A: the actual adjacent foil under its base cut

For the actual adjacent foil rotation `q = ffFoilAdjacentCoord b = (c, s)` (scalar arity
`P = b + 2`, `λ = ffGapAdjacent b`, `c = 2λ − 1`) let `V = q²` be the actual two-tick rotation,
with coordinates `(a, β) = (c² − s², 2sc)`. On the actual adjacent chart, with the actual base
cut `C = P (r249Base p b)`:

* `cl104_a_closed`: `a = 1 − 8λ(1 − λ)` (the native compressed two-tick scalar);
* `cl104_beta_sq`: `β² = 1 − a²`, and `cl104_beta_ne_zero`: `β ≠ 0` for every arity;
* `cl104_compressed_two_tick`: `C V C (x, y) = (a x, 0)` on the chart;
* `cl104_projected_powers`: `(C V C)^n (x, y) = (aⁿ x, 0)`;
* `cl104_final_read_contrast`: `C V² C (x, y) = ((a² − β²) x, 0)`, so the single final read
  after two two-ticks differs from the twice-projected evolution by `−β² x`;
* `cl104_return_witness`: the dark chart vector `(0, 1)` has zero base-cut read, but after one
  two-tick its base-cut read is `(−β, 0) ≠ 0`: the original foil returns hidden amplitude.
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize

set_option maxHeartbeats 4000000

/-! ## Native powers of a real scalar -/

/-- `cl104Pow a n = aⁿ`. -/
def cl104Pow (a : F) (n : TreeN) : F := UnaryPath.iterate (fun z => a * z) n 𝟙

theorem cl104_pow_zero (a : F) : cl104Pow a TreeN.zero = 𝟙 := rfl

theorem cl104_pow_succ (a : F) (n : TreeN) : cl104Pow a (TreeN.succ n) = a * cl104Pow a n := rfl

/-! ## Two-tick coordinates -/

def cl104C (b : TreeN) : F := (ffFoilAdjacentCoord b).1
def cl104S (b : TreeN) : F := (ffFoilAdjacentCoord b).2
/-- Two-tick compressed scalar `a = c² − s²`. -/
def cl104A (b : TreeN) : F := cl104C b * cl104C b + -(cl104S b * cl104S b)
/-- Two-tick transfer coefficient `β = 2sc` (written `s c + c s`). -/
def cl104Beta (b : TreeN) : F := cl104S b * cl104C b + cl104C b * cl104S b

abbrev cl104Two : TreeN := TreeN.succ (TreeN.succ TreeN.zero)

theorem cl104_unit (b : TreeN) : cl104C b * cl104C b + cl104S b * cl104S b = 𝟙 := by
  have h := r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b ⟨TreeN.zero, TreeN.zero_lt_succ _⟩)
  exact h

theorem cl104_two_tick (b : TreeN) :
    r240Powers (ffFoilAdjacentCoord b) cl104Two = (cl104A b, cl104Beta b) := by
  change r173RotationMul (ffFoilAdjacentCoord b)
      (r173RotationMul (ffFoilAdjacentCoord b) r173RotationOne) = _
  unfold r173RotationMul r173RotationOne cl104A cl104Beta cl104C cl104S
  simp only [mul_one, mul_zero, neg_zero, add_zero]

theorem cl104_beta_sq (b : TreeN) : cl104Beta b * cl104Beta b + cl104A b * cl104A b = 𝟙 := by
  have hu := cl104_unit b
  have he : cl104Beta b * cl104Beta b + cl104A b * cl104A b =
      (cl104C b * cl104C b + cl104S b * cl104S b) * (cl104C b * cl104C b + cl104S b * cl104S b) := by
    unfold cl104Beta cl104A
    let pc := PE.var TreeN.zero
    let ps := PE.var (TreeN.succ TreeN.zero)
    have hc : polyCheck ((ps*pc + pc*ps)*(ps*pc + pc*ps) + (pc*pc + -(ps*ps))*(pc*pc + -(ps*ps)))
        ((pc*pc + ps*ps)*(pc*pc + ps*ps)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [cl104C b, cl104S b]) hc
  rw [he, hu, one_mul]

/-- The actual first coordinate is `2λ − 1`. -/
theorem cl104_c_lambda (b : TreeN) :
    cl104C b = (𝟙+𝟙) * ofQ (ffGapAdjacent b) + -𝟙 := rfl

theorem cl104_a_closed (b : TreeN) :
    cl104A b = 𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))) * (ofQ (ffGapAdjacent b) * (𝟙 + -ofQ (ffGapAdjacent b)))) := by
  have hu := cl104_unit b
  have he : cl104A b = ((𝟙+𝟙)*(cl104C b*cl104C b) + -𝟙) +
      (𝟙 + -(cl104C b * cl104C b + cl104S b * cl104S b)) := by
    unfold cl104A
    let pc := PE.var TreeN.zero
    let ps := PE.var (TreeN.succ TreeN.zero)
    have hc : polyCheck (pc*pc + -(ps*ps))
        (((PE.one+PE.one)*(pc*pc) + -PE.one) + (PE.one + -(pc*pc + ps*ps))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [cl104C b, cl104S b]) hc
  rw [he, hu, add_neg_cancel, add_zero, cl104_c_lambda]
  let pl := PE.var TreeN.zero
  have hc : polyCheck ((PE.one+PE.one)*(((PE.one+PE.one)*pl + -PE.one)*((PE.one+PE.one)*pl + -PE.one)) + -PE.one)
      (PE.one + -(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one)))*(pl*(PE.one + -pl)))) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (ffGapAdjacent b)]) hc

/-! ## The transfer coefficient is nonzero -/

private theorem cl104_two_pos : (𝟘 : QStar) < 𝟙+𝟙 := by
  have h := add_lt_add_of_lt_of_le (zero_lt_one (K := QStar)) (le_of_lt (zero_lt_one (K := QStar)))
  rwa [add_zero] at h

private theorem cl104_lambda_pos (b : TreeN) : (𝟘 : QStar) < ffGapAdjacent b :=
  (p3cy_adjacent_angle_strict b ⟨TreeN.zero, TreeN.zero_lt_succ _⟩).1

private theorem cl104_lambda_lt_one (b : TreeN) : ffGapAdjacent b < 𝟙 :=
  (p3cy_adjacent_angle_strict b ⟨TreeN.zero, TreeN.zero_lt_succ _⟩).2

private theorem cl104_four_lambda_le (b : TreeN) :
    ((𝟙+𝟙)*(𝟙+𝟙)) * ffGapAdjacent b ≤ (𝟙 : QStar) := by
  have hq2 : (𝟙+𝟙 : QStar) ≤ r249P b := by
    change (𝟙+𝟙 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b))
    have hle : TreeN.PathLE (TreeN.succ (TreeN.succ TreeN.zero)) (TreeN.succ (TreeN.succ b)) :=
      TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le b))
    have h := natCast_le (K := QStar) hle
    have h2 : natCast (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) = 𝟙+𝟙 := by
      rw [← natCast_one, ← natCast_add]; rfl
    rw [h2] at h
    exact h
  have h2pos : (𝟘 : QStar) < 𝟙+𝟙 := cl104_two_pos
  have hi := inv_le_inv h2pos hq2
  have hipos := inv_pos h2pos
  have hqi : (𝟘 : QStar) ≤ inv (r249P b) := le_of_lt (inv_pos (lt_of_lt_of_le h2pos hq2))
  have hsq : inv (r249P b) * inv (r249P b) ≤ inv (𝟙+𝟙) * inv (𝟙+𝟙) :=
    le_trans (mul_le_mul_of_nonneg_left hqi hi) (mul_le_mul_of_nonneg_right (le_of_lt hipos) hi)
  have hl := le_trans (ff_gap_adjacent_le_inv_square b) hsq
  have h4 := mul_le_mul_of_nonneg_left (le_of_lt (mul_pos h2pos h2pos)) hl
  have hne : (𝟙+𝟙 : QStar) ≠ 𝟘 := ne_zero_of_pos h2pos
  have hc : ((𝟙+𝟙)*(𝟙+𝟙)) * (inv (𝟙+𝟙) * inv (𝟙+𝟙)) = (𝟙 : QStar) := by
    have he : (((𝟙 : QStar)+𝟙)*(𝟙+𝟙)) * (inv ((𝟙 : QStar)+𝟙) * inv (𝟙+𝟙)) =
        (((𝟙 : QStar)+𝟙) * inv (𝟙+𝟙)) * ((𝟙+𝟙) * inv (𝟙+𝟙)) := by
      have hc : polyCheck (((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))
          (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) = true := by
        decide +kernel
      exact polyCheck_sound (ρ := lookup [(𝟙+𝟙 : QStar), inv (𝟙+𝟙)]) hc
    rw [he, mul_inv_cancel' hne, mul_one]
  rw [hc] at h4
  exact h4

/-- `β² = 16 λ (1 − λ) (1 − 2λ)²` as an actual rational number. -/
def cl104BetaSqQ (b : TreeN) : QStar :=
  (((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+𝟙)*(𝟙+𝟙))) * (ffGapAdjacent b * (𝟙 + -ffGapAdjacent b)) *
    ((𝟙 + -((𝟙+𝟙)*ffGapAdjacent b)) * (𝟙 + -((𝟙+𝟙)*ffGapAdjacent b)))

theorem cl104_beta_sq_rational (b : TreeN) : cl104Beta b * cl104Beta b = ofQ (cl104BetaSqQ b) := by
  have h := cl104_beta_sq b
  have hb : cl104Beta b * cl104Beta b = 𝟙 + -(cl104A b * cl104A b) := by
    rw [← h, add_assoc, add_neg_cancel, add_zero]
  rw [hb, cl104_a_closed]
  unfold cl104BetaSqQ
  simp only [ofQ_mul, ofQ_add, ofQ_neg, ofQ_one]
  let pl := PE.var TreeN.zero
  have hc : polyCheck (PE.one + -((PE.one + -(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one)))*(pl*(PE.one + -pl))))*
      (PE.one + -(((PE.one+PE.one)*((PE.one+PE.one)*(PE.one+PE.one)))*(pl*(PE.one + -pl))))))
      ((((PE.one+PE.one)*(PE.one+PE.one))*((PE.one+PE.one)*(PE.one+PE.one))) * (pl * (PE.one + -pl)) *
        ((PE.one + -((PE.one+PE.one)*pl)) * (PE.one + -((PE.one+PE.one)*pl)))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (ffGapAdjacent b)]) hc

theorem cl104_beta_sq_pos (b : TreeN) : (𝟘 : QStar) < cl104BetaSqQ b := by
  have hl := cl104_lambda_pos b
  have h1 : (𝟘 : QStar) < 𝟙 + -ffGapAdjacent b := by
    have h := add_lt_add_right (-ffGapAdjacent b) (cl104_lambda_lt_one b)
    rwa [add_neg_cancel] at h
  have h2pos : (𝟘 : QStar) < 𝟙+𝟙 := cl104_two_pos
  have h2 : (𝟘 : QStar) < 𝟙 + -((𝟙+𝟙)*ffGapAdjacent b) := by
    have h4 := cl104_four_lambda_le b
    have hlt : (𝟙+𝟙)*ffGapAdjacent b < 𝟙 := by
      have hpos : (𝟘 : QStar) < (𝟙+𝟙)*ffGapAdjacent b := mul_pos h2pos hl
      have he : ((𝟙+𝟙)*(𝟙+𝟙))*ffGapAdjacent b = (𝟙+𝟙)*ffGapAdjacent b + (𝟙+𝟙)*ffGapAdjacent b := by
        let pl := PE.var TreeN.zero
        have hc : polyCheck (((PE.one+PE.one)*(PE.one+PE.one))*pl)
            ((PE.one+PE.one)*pl + (PE.one+PE.one)*pl) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
      rw [he] at h4
      have hh := lt_of_lt_of_le (add_lt_add_left ((𝟙+𝟙)*ffGapAdjacent b) hpos) h4
      rwa [add_zero] at hh
    have h := add_lt_add_right (-((𝟙+𝟙)*ffGapAdjacent b)) hlt
    rwa [add_neg_cancel] at h
  unfold cl104BetaSqQ
  have h16 : (𝟘 : QStar) < ((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+𝟙)*(𝟙+𝟙)) :=
    mul_pos (mul_pos h2pos h2pos) (mul_pos h2pos h2pos)
  exact mul_pos (mul_pos h16 (mul_pos hl h1)) (mul_pos h2 h2)

theorem cl104_beta_ne_zero (b : TreeN) : cl104Beta b ≠ 𝟘 := by
  intro h
  have hs := cl104_beta_sq_rational b
  rw [h, mul_zero, ← ofQ_zero] at hs
  have he := ofQ_injective hs
  exact (ne_of_lt (cl104_beta_sq_pos b)) he

/-! ## The actual chart under the base cut -/

local notation "V" => fun (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) =>
  omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) n
local notation "C" => fun (p : N) (b : TreeN) => P p (r249Base p b)
local notation "Ch" => ffFoilAdjacentChart

theorem cl104_two_tick_chart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) cl104Two
      (Ch p b c x y) =
      Ch p b c (cl104A b * x + -(cl104Beta b * y)) (cl104Beta b * x + cl104A b * y) := by
  rw [ff_foil_adjacent_actual_iterate, cl104_two_tick]
  rfl

/-- The compressed two-tick: `C V C (x, y) = (a x, 0)`. -/
theorem cl104_compressed_two_tick (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    P p (r249Base p b) (omegaHaarCompletion_responseIterate p (r249Base p b)
      (r249Deep p b (TreeN.succ b) [c]) cl104Two (P p (r249Base p b) (Ch p b c x y))) =
      Ch p b c (cl104A b * x) 𝟘 := by
  rw [ff_foil_base_cut_on_chart, cl104_two_tick_chart, ff_foil_base_cut_on_chart, mul_zero,
    neg_zero, add_zero]

/-- One compressed two-tick step `x ↦ C V C x`. -/
def cl104Compressed (p : N) (b : TreeN) (c : Child (r248Arity b))
    (z : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  P p (r249Base p b) (omegaHaarCompletion_responseIterate p (r249Base p b)
    (r249Deep p b (TreeN.succ b) [c]) cl104Two (P p (r249Base p b) z))

/-- Projected powers: `(C V C)ⁿ (x, y) = (aⁿ x, 0)` for `n ≥ 1`, and the identity for `n = 0`. -/
theorem cl104_projected_powers (p : N) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) (x y : F) :
    UnaryPath.iterate (cl104Compressed p b c) (TreeN.succ n) (Ch p b c x y) =
      Ch p b c (cl104Pow (cl104A b) (TreeN.succ n) * x) 𝟘 := by
  induction n with
  | nil =>
    change cl104Compressed p b c (Ch p b c x y) = _
    unfold cl104Compressed
    rw [cl104_compressed_two_tick]
    change Ch p b c (cl104A b * x) 𝟘 = Ch p b c ((cl104A b * 𝟙) * x) 𝟘
    rw [mul_one]
  | cons h n ih =>
    cases h
    change cl104Compressed p b c (UnaryPath.iterate (cl104Compressed p b c) (TreeN.succ n) (Ch p b c x y)) = _
    rw [ih]
    unfold cl104Compressed
    rw [cl104_compressed_two_tick]
    change Ch p b c (cl104A b * (cl104Pow (cl104A b) (TreeN.succ n) * x)) 𝟘 =
      Ch p b c ((cl104A b * cl104Pow (cl104A b) (TreeN.succ n)) * x) 𝟘
    rw [mul_assoc]

/-- Final read after two two-ticks: `C V² C (x, y) = ((a² − β²) x, 0)`. -/
theorem cl104_final_read (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    P p (r249Base p b) (omegaHaarCompletion_responseIterate p (r249Base p b)
      (r249Deep p b (TreeN.succ b) [c]) cl104Two
      (omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) cl104Two
        (P p (r249Base p b) (Ch p b c x y)))) =
      Ch p b c ((cl104A b * cl104A b + -(cl104Beta b * cl104Beta b)) * x) 𝟘 := by
  rw [ff_foil_base_cut_on_chart, cl104_two_tick_chart, cl104_two_tick_chart, ff_foil_base_cut_on_chart]
  congr 1
  let pa := PE.var TreeN.zero
  let pb := PE.var (TreeN.succ TreeN.zero)
  let px := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  have hc : polyCheck (pa*(pa*px + -(pb*PE.zero)) + -(pb*(pb*px + pa*PE.zero)))
      ((pa*pa + -(pb*pb))*px) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [cl104A b, cl104Beta b, x]) hc

/-- Contrast of reads: final read minus twice-projected read is `−β² x`, nonzero for `x ≠ 0`. -/
theorem cl104_final_read_contrast (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    (ffFoilAdjacentRead p b c (P p (r249Base p b) (omegaHaarCompletion_responseIterate p (r249Base p b)
      (r249Deep p b (TreeN.succ b) [c]) cl104Two
      (omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) cl104Two
        (P p (r249Base p b) (Ch p b c x y)))))).1 =
    (ffFoilAdjacentRead p b c (UnaryPath.iterate (cl104Compressed p b c) cl104Two (Ch p b c x y))).1 +
      -((cl104Beta b * cl104Beta b) * x) := by
  rw [cl104_final_read, cl104_projected_powers, ff_foil_adjacent_read_chart, ff_foil_adjacent_read_chart]
  change (cl104A b * cl104A b + -(cl104Beta b * cl104Beta b)) * x =
    (cl104A b * (cl104A b * 𝟙)) * x + -((cl104Beta b * cl104Beta b) * x)
  let pa := PE.var TreeN.zero
  let pb := PE.var (TreeN.succ TreeN.zero)
  let px := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  have hc : polyCheck ((pa*pa + -(pb*pb))*px) ((pa*(pa*PE.one))*px + -((pb*pb)*px)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [cl104A b, cl104Beta b, x]) hc

/-- Return witness: the dark vector `(0, 1)` is invisible to the base cut, but one two-tick later
its base-cut read is `(−β, 0)` with `β ≠ 0`. -/
theorem cl104_return_witness (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    ffFoilAdjacentRead p b c (P p (r249Base p b) (Ch p b c 𝟘 𝟙)) = (𝟘, 𝟘) ∧
    ffFoilAdjacentRead p b c (P p (r249Base p b) (omegaHaarCompletion_responseIterate p (r249Base p b)
      (r249Deep p b (TreeN.succ b) [c]) cl104Two (Ch p b c 𝟘 𝟙))) = (-cl104Beta b, 𝟘) ∧
    -cl104Beta b ≠ 𝟘 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ff_foil_base_cut_on_chart, ff_foil_adjacent_read_chart]
  · rw [cl104_two_tick_chart, ff_foil_base_cut_on_chart, ff_foil_adjacent_read_chart]
    congr 1
    rw [mul_zero, zero_add, mul_one]
  · intro h
    apply cl104_beta_ne_zero b
    have hh := congrArg (fun z : F => -z) h
    simp only [neg_neg, neg_zero] at hh
    exact hh

end LocalStar.Rootless
