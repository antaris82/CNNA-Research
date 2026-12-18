import Mathlib
import FoilCandidate.FoilFlowBridge
import Phase3_0212.C109Feeder

namespace CNNA.PaperFPhaseBorn

open scoped BigOperators
open LocalStar.Rootless CNNAComparison CNNA.FoilClassical

def phaseStep (z : ℚ × ℚ) : ℚ × ℚ :=
  ((-3*z.1-7*z.2)/4, (z.1-3*z.2)/4)

def phaseOrbit : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => phaseStep (phaseOrbit n)

theorem phase_norm (n : ℕ) :
    (phaseOrbit n).1^2 + 7*(phaseOrbit n).2^2 = 1 := by
  induction n with
  | zero => norm_num [phaseOrbit]
  | succ n ih =>
      simp only [phaseOrbit, phaseStep, Prod.fst, Prod.snd]
      nlinarith only [ih]

noncomputable def phasePoint (n : ℕ) : ℂ :=
  ⟨((phaseOrbit n).1 : ℝ), ((phaseOrbit n).2 : ℝ) * Real.sqrt 7⟩

noncomputable def binaryMultiplier : ℂ := ⟨-3/4, Real.sqrt 7/4⟩

theorem phase_power (n : ℕ) : phasePoint n = binaryMultiplier^n := by
  induction n with
  | zero =>
      apply Complex.ext <;> norm_num [phasePoint, phaseOrbit]
  | succ n ih =>
      rw [pow_succ', ← ih]
      have hs : (Real.sqrt 7)^2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
      apply Complex.ext
      · simp only [phasePoint, phaseOrbit, phaseStep, binaryMultiplier,
          Complex.mul_re, Complex.mk_re, Complex.mk_im]
        push_cast
        linear_combination ((phaseOrbit n).2 : ℝ) / 4 * hs
      · simp only [phasePoint, phaseOrbit, phaseStep, binaryMultiplier,
          Complex.mul_im, Complex.mk_re, Complex.mk_im]
        push_cast
        ring

noncomputable def weight (n : ℕ) : ℝ :=
  1/2 + (((phaseOrbit n).1 * (phaseOrbit n).2 : ℚ) : ℝ) * Real.sqrt 7

theorem weight_is_register_square (n : ℕ) :
    weight n = ((phasePoint n).re + (phasePoint n).im)^2/2 := by
  have hn : ((phaseOrbit n).1 : ℝ)^2 + 7*((phaseOrbit n).2 : ℝ)^2 = 1 := by
    exact_mod_cast phase_norm n
  have hs : (Real.sqrt 7)^2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [weight, phasePoint, Complex.mk_re, Complex.mk_im, Rat.cast_mul]
  calc
    _ = (1 + 2*((phaseOrbit n).1 : ℝ)*((phaseOrbit n).2 : ℝ)*Real.sqrt 7)/2 := by ring
    _ = _ := by
      rw [← hn]
      linear_combination -( ((phaseOrbit n).2 : ℝ)^2 / 2) * hs

private theorem adjacent_binary_multiplier : adjacentResponse 0 = binaryMultiplier := by
  have hλ : adjacentLambda 0 = (1:ℝ)/8 := by norm_num [adjacentLambda]
  have hs : Real.sqrt ((1-(1:ℝ)/8)*(1/8)) = Real.sqrt 7/8 := by
    rw [show (1-(1:ℝ)/8)*(1/8) = 7/64 by norm_num,
      Real.sqrt_div (by norm_num : (0:ℝ) ≤ 7)]
    norm_num
  rw [adjacentResponse, hλ, hs]
  apply Complex.ext <;> norm_num [binaryMultiplier, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] <;> ring

theorem binary_phase_evaluation (p : OmegaNode TreeN.zero)
    (c : Child (r248Arity (path 0))) (n : ℕ) :
    evaluatedCoord (r240Powers (ffFoilAdjacentCoord (path 0)) (path n)) = phasePoint n := by
  have hx : realInput ((1 : ℂ).re) = (𝟙 : TreeR QStar) := by
    apply real_injective
    rw [realInput_spec, real_one, Complex.one_re]
  have hy : realInput ((1 : ℂ).im) = (𝟘 : TreeR QStar) := by
    apply real_injective
    rw [realInput_spec, real_zero, Complex.one_im]
  have he := observed_exact p 0 n c (1 : ℂ)
  unfold observed at he
  dsimp only at he
  rw [hx, hy, ff_foil_adjacent_actual_read,
    show ((𝟙 : TreeR QStar), (𝟘 : TreeR QStar)) = r173RotationOne from rfl,
    r173Rotation_mul_one, mul_one, adjacent_binary_multiplier, ← phase_power] at he
  exact he

theorem binary_register_weight (g : FFLateralSite) (hg : g.arity = TreeN.zero)
    (f m : TreeN) (c : Child (r248Arity (path 0))) (n : ℕ) :
    let p := ffFoilFeederAnchor g
    let z := r240Powers (ffFoilAdjacentCoord (path 0)) (path n)
    realValue (omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p
      (ffDRPRegisterCut g false) (c109State g (path 0) f m c z.1 z.2))) = weight n := by
  dsimp only
  let z := r240Powers (ffFoilAdjacentCoord (path 0)) (path n)
  have hz : evaluatedCoord z = phasePoint n := binary_phase_evaluation (ffFoilFeederAnchor g) c n
  have hx := congrArg Complex.re hz
  have hy := congrArg Complex.im hz
  simp only [evaluatedCoord, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at hx hy
  have hh := congrArg realValue c109_half_double
  rw [real_add, real_one] at hh
  have hhalf : realValue c109Half = 1/2 := by linarith only [hh]
  change realValue (omegaHaarCompletion_energy _ (omegaHaarCompletion_reminimize _
    (ffDRPRegisterCut g false) (c109State g (path 0) f m c z.1 z.2))) = weight n
  rw [(c109_feeder_register_energies g hg (path 0) f m c z.1 z.2).1,
    real_mul, real_mul, real_add, hx, hy, hhalf, weight_is_register_square] <;> ring

theorem weight_bounds (n : ℕ) : 0 ≤ weight n ∧ weight n ≤ 1 := by
  have hn : (phasePoint n).re^2 + (phasePoint n).im^2 = 1 := by
    have hu : ((phaseOrbit n).1 : ℝ)^2 + 7*((phaseOrbit n).2 : ℝ)^2 = 1 := by
      exact_mod_cast phase_norm n
    simp only [phasePoint, Complex.mk_re, Complex.mk_im, mul_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    nlinarith only [hu]
  rw [weight_is_register_square]
  constructor
  · positivity
  · nlinarith only [hn, sq_nonneg ((phasePoint n).re - (phasePoint n).im)]

def prefixCoeff (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (phaseOrbit k).1 * (phaseOrbit k).2

noncomputable def prefixWeight (n : ℕ) : ℝ :=
  (n : ℝ)/2 + (prefixCoeff n : ℝ)*Real.sqrt 7

theorem prefix_succ (n : ℕ) : prefixWeight (n+1) = prefixWeight n + weight n := by
  simp [prefixWeight, prefixCoeff, weight, Finset.sum_range_succ, Nat.cast_succ]
  ring

theorem quarter_noncollision (seed : ℚ) (hs : seed = 1/4 ∨ seed = 3/4)
    (n : ℕ) (k : ℤ) : (seed : ℝ) + prefixWeight n ≠ (k : ℝ) := by
  intro he
  by_cases hb : prefixCoeff n = 0
  · have hn : seed + (n : ℚ)/2 = (k : ℚ) := by
      unfold prefixWeight at he
      simp only [hb, Rat.cast_zero, zero_mul, add_zero] at he
      exact_mod_cast he
    rcases hs with rfl | rfl
    · have hq : (1 : ℚ) + 2*(n : ℚ) = 4*(k : ℚ) := by linarith
      have hi : (1 : ℤ) + 2*(n : ℤ) = 4*k := by exact_mod_cast hq
      omega
    · have hq : (3 : ℚ) + 2*(n : ℚ) = 4*(k : ℚ) := by linarith
      have hi : (3 : ℤ) + 2*(n : ℤ) = 4*k := by exact_mod_cast hq
      omega
  · have hirr : Irrational (Real.sqrt 7) := by
      simpa using (by decide : Nat.Prime 7).irrational_sqrt
    apply hirr
    refine ⟨((k : ℚ)-seed-(n : ℚ)/2)/prefixCoeff n, ?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb)).2
    unfold prefixWeight at he
    rw [mul_comm]
    linarith only [he]

private theorem floor_complement (x : ℝ) (m : ℤ)
    (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    ⌊x⌋ + ⌊(m : ℝ)-x⌋ = m-1 := by
  have hlo : (↑⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (Ne.symm (hx ⌊x⌋))
  have hhi := Int.lt_floor_add_one x
  have hp : ⌊(m : ℝ)-x⌋ = m-1-⌊x⌋ := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith only [hlo, hhi]
  rw [hp]
  omega

noncomputable def leftTotal (seed : ℚ) (n : ℕ) : ℤ :=
  ⌊(seed : ℝ) + prefixWeight n⌋

noncomputable def rightTotal (seed : ℚ) (n : ℕ) : ℤ :=
  ⌊((n : ℝ)+1) - ((seed : ℝ) + prefixWeight n)⌋

theorem total_counts (seed : ℚ) (hs : seed = 1/4 ∨ seed = 3/4) (n : ℕ) :
    leftTotal seed n + rightTotal seed n = (n : ℤ) := by
  unfold leftTotal rightTotal
  have he := floor_complement ((seed : ℝ)+prefixWeight n) ((n : ℤ)+1)
    (quarter_noncollision seed hs n)
  push_cast at he
  omega

theorem each_tick (seed : ℚ) (hs : seed = 1/4 ∨ seed = 3/4) (n : ℕ) :
    let a := leftTotal seed (n+1) - leftTotal seed n
    let b := rightTotal seed (n+1) - rightTotal seed n
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  have hl : leftTotal seed n ≤ leftTotal seed (n+1) := by
    unfold leftTotal
    apply Int.floor_mono
    rw [prefix_succ]
    linarith only [(weight_bounds n).1]
  have hr : rightTotal seed n ≤ rightTotal seed (n+1) := by
    unfold rightTotal
    apply Int.floor_mono
    rw [prefix_succ, Nat.cast_succ]
    linarith only [(weight_bounds n).2]
  have h₀ := total_counts seed hs n
  have h₁ := total_counts seed hs (n+1)
  dsimp only
  omega

#print axioms phase_power
#print axioms weight_is_register_square
#print axioms binary_phase_evaluation
#print axioms binary_register_weight
#print axioms quarter_noncollision
#print axioms each_tick

end CNNA.PaperFPhaseBorn
