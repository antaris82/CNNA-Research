import Phase3_0200.FoilRegionalNative
import FoilCandidate.FoilChordClock

open Filter Topology LocalStar.Rootless CNNAComparison
namespace CNNA.FoilClassical

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar

def baseRead (p : N) (n m : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) : ℝ :=
  let b := path n
  realValue (ffFoilAdjacentRead p b c
    (omegaHaarCompletion_reminimize p (r249Base p b)
      (omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) (path m)
        (ffFoilAdjacentChart p b c (realInput z.re) (realInput z.im))))).1

theorem base_read_exact (p : N) (n m : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) :
    baseRead p n m c z = (adjacentResponse n ^ m * z).re := by
  rw [← observed_exact p n m c z]
  unfold observed baseRead
  dsimp only
  rw [ff_foil_base_cut_iterate_read,ff_foil_adjacent_actual_read]
  simp [evaluatedCoord]

theorem base_read_zero_step (p : N) (n : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) :
    baseRead p n 0 c z = z.re := by simp [base_read_exact]

theorem base_read_power_sign_blind (p : N) (n m : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) :
    (baseRead p n m c (-z))^2 = (baseRead p n m c z)^2 := by
  rw [base_read_exact,base_read_exact,mul_neg,Complex.neg_re,neg_sq]

private theorem lam_bound (n : ℕ) : 0 ≤ adjacentLambda n ∧ adjacentLambda n ≤ 1/4 := by
  unfold adjacentLambda
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (n:ℝ))]

theorem doubled_real_imag (n : ℕ) :
    (adjacentResponse n ^ 2).re = 1 - (chord n)^2/2 ∧
    (adjacentResponse n ^ 2).im = (2*adjacentLambda n-1)*chord n := by
  let lam := adjacentLambda n
  have hh : 0 ≤ 1-lam := by linarith [(lam_bound n).2]
  have hroot : 0 ≤ adjacentRoot n := by unfold adjacentRoot adjacentR; positivity
  have hv : Real.sqrt ((1-lam)*lam) = Real.sqrt (1-lam)*adjacentRoot n := by
    have he : Real.sqrt lam = adjacentRoot n := by
      change Real.sqrt (adjacentLambda n) = adjacentRoot n
      rw [← adjacentRoot_sq n,Real.sqrt_sq hroot]
    rw [Real.sqrt_mul hh,he]
  have hsq : (Real.sqrt (1-lam)*adjacentRoot n)^2 = (1-lam)*lam := by
    rw [mul_pow,Real.sq_sqrt hh,adjacentRoot_sq n]
  let d := Real.sqrt (1-lam)*adjacentRoot n
  change d^2 = (1-lam)*lam at hsq
  change Real.sqrt ((1-lam)*lam) = d at hv
  have hch : chord n = 4*d := rfl
  unfold adjacentResponse
  change (((↑(2*lam-1):ℂ) + (↑(2*Real.sqrt ((1-lam)*lam)):ℂ)*Complex.I)^2).re =
    1 - (chord n)^2/2 ∧
    (((↑(2*lam-1):ℂ) + (↑(2*Real.sqrt ((1-lam)*lam)):ℂ)*Complex.I)^2).im =
    (2*lam-1)*chord n
  rw [hv,hch]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,sub_zero,add_zero,zero_add,mul_one]
  constructor
  · nlinarith [hsq]
  · ring

theorem base_read_double (p : N) (n : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) :
    baseRead p n 2 c z = (1 - (chord n)^2/2)*z.re + ((1-2*adjacentLambda n)*chord n)*z.im := by
  rw [base_read_exact,Complex.mul_re,(doubled_real_imag n).1,(doubled_real_imag n).2]
  ring

theorem base_read_rate (p : N) (n : ℕ) (c : Child (r248Arity (path n))) (z : ℂ) :
    (baseRead p n 2 c z - baseRead p n 0 c z)/chord n =
      -(chord n/2)*z.re + (1-2*adjacentLambda n)*z.im := by
  rw [base_read_double,base_read_zero_step]
  field_simp [(chord_pos n).ne']; ring

private theorem lambda_zero : Tendsto adjacentLambda atTop (𝓝 0) := by
  have hr : Tendsto adjacentR atTop (𝓝 0) := by
    unfold adjacentR
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n => Real.sqrt (1 - adjacentR n)) atTop (𝓝 1) := by
    simpa only [sub_zero,Real.sqrt_one] using ((tendsto_const_nhds (x := (1:ℝ))).sub hr).sqrt
  have h : Tendsto adjacentRoot atTop (𝓝 0) := by
    unfold adjacentRoot
    simpa only [mul_zero] using hs.mul hr
  simpa only [adjacentRoot_sq,zero_pow (by decide : (2:ℕ) ≠ 0)] using h.pow 2

theorem base_read_derivative_limit (p : N) (c : ∀ n : ℕ, Child (r248Arity (path n))) (z : ℂ) :
    Tendsto (fun n => (baseRead p n 2 (c n) z - baseRead p n 0 (c n) z)/chord n)
      atTop (𝓝 z.im) := by
  simp only [base_read_rate]
  have h1 := (chord_tends_zero.div_const (2:ℝ)).neg.mul_const z.re
  have h2 := ((tendsto_const_nhds (x := (1:ℝ))).sub (lambda_zero.const_mul (2:ℝ))).mul_const z.im
  simpa only [zero_div,neg_zero,zero_mul,mul_zero,sub_zero,one_mul,zero_add] using h1.add h2

private theorem beta_pos (n : ℕ) : 0 < (1-2*adjacentLambda n)*chord n :=
  mul_pos (by linarith [(lam_bound n).2]) (chord_pos n)

theorem base_read_pair_injective (p : N) (n : ℕ) (c : Child (r248Arity (path n))) :
    Function.Injective (fun z : ℂ => (baseRead p n 0 c z,baseRead p n 2 c z)) := by
  intro z w h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only at hx hy
  rw [base_read_zero_step,base_read_zero_step] at hx
  rw [base_read_double,base_read_double,hx] at hy
  apply Complex.ext hx
  exact mul_left_cancel₀ (beta_pos n).ne' (add_left_cancel hy)

theorem base_read_noise_bound (p : N) (n : ℕ) (c : Child (r248Arity (path n))) (z : ℂ)
    (u v ε₀ ε₁ : ℝ) (hu : |u-baseRead p n 0 c z| ≤ ε₀) (hv : |v-baseRead p n 2 c z| ≤ ε₁) :
    |(v-u)/chord n - z.im| ≤ chord n/2*|z.re| + 2*adjacentLambda n*|z.im| + (ε₀+ε₁)/chord n := by
  let a := baseRead p n 0 c z
  let b := baseRead p n 2 c z
  let e := (v-b)-(u-a)
  have he : |e| ≤ ε₀+ε₁ := by
    have hh := abs_sub (v-b) (u-a)
    exact hh.trans (by linarith)
  have hde : (v-u)/chord n-z.im =
      (-(chord n/2)*z.re + -(2*adjacentLambda n*z.im)) + e/chord n := by
    unfold e a b
    rw [base_read_double,base_read_zero_step]
    field_simp [(chord_pos n).ne']; ring
  rw [hde]
  refine (abs_add_le _ _).trans ?_
  have hA := abs_add_le (-(chord n/2)*z.re) (-(2*adjacentLambda n*z.im))
  have h₁ : |-(chord n/2)*z.re| = chord n/2*|z.re| := by
    rw [neg_mul,abs_neg,abs_mul,abs_of_nonneg (by linarith [chord_pos n] : 0 ≤ chord n/2)]
  have h₂ : |-(2*adjacentLambda n*z.im)| = 2*adjacentLambda n*|z.im| := by
    rw [abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (lam_bound n).1)]
  rw [h₁,h₂] at hA
  rw [abs_div,abs_of_pos (chord_pos n)]
  exact add_le_add hA (div_le_div_of_nonneg_right he (chord_pos n).le)

theorem opposite_phase_noise_overlap (p : N) (n : ℕ) (c : Child (r248Arity (path n)))
    (x y ε : ℝ) (h : (1-2*adjacentLambda n)*chord n*|y| ≤ ε) :
    let plus : ℂ := ⟨x,y⟩
    let minus : ℂ := ⟨x,-y⟩
    baseRead p n 0 c plus = baseRead p n 0 c minus ∧
      ∃ v : ℝ, |v-baseRead p n 2 c plus| ≤ ε ∧ |v-baseRead p n 2 c minus| ≤ ε := by
  dsimp only
  constructor
  · rw [base_read_zero_step,base_read_zero_step]
  · refine ⟨(1-(chord n)^2/2)*x, ?_, ?_⟩
    · rw [base_read_double]
      change |(1-(chord n)^2/2)*x - ((1-(chord n)^2/2)*x + (1-2*adjacentLambda n)*chord n*y)| ≤ ε
      rw [show (1-(chord n)^2/2)*x - ((1-(chord n)^2/2)*x + (1-2*adjacentLambda n)*chord n*y)
        = -((1-2*adjacentLambda n)*chord n*y) by ring, abs_neg,abs_mul,abs_of_pos (beta_pos n)]
      exact h
    · rw [base_read_double]
      change |(1-(chord n)^2/2)*x - ((1-(chord n)^2/2)*x + (1-2*adjacentLambda n)*chord n*(-y))| ≤ ε
      rw [show (1-(chord n)^2/2)*x - ((1-(chord n)^2/2)*x + (1-2*adjacentLambda n)*chord n*(-y))
        = (1-2*adjacentLambda n)*chord n*y by ring,abs_mul,abs_of_pos (beta_pos n)]
      exact h

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.base_read_exact
#print axioms CNNA.FoilClassical.base_read_zero_step
#print axioms CNNA.FoilClassical.base_read_power_sign_blind
#print axioms CNNA.FoilClassical.doubled_real_imag
#print axioms CNNA.FoilClassical.base_read_double
#print axioms CNNA.FoilClassical.base_read_rate
#print axioms CNNA.FoilClassical.base_read_derivative_limit
#print axioms CNNA.FoilClassical.base_read_pair_injective
#print axioms CNNA.FoilClassical.base_read_noise_bound
#print axioms CNNA.FoilClassical.opposite_phase_noise_overlap
