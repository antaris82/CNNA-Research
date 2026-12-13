import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

open Filter Topology
namespace CNNA.FoilClassical

noncomputable def variations (v : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => variations v n + if v n * v (n+1) < 0 then 1 else 0

def sturmPair (A B : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,A)
  | n+1 => let r := sturmPair A B n; (r.2, A*r.2-B^2*r.1)

theorem sturm_sine (φ B : ℝ) (hs : Real.sin φ ≠ 0) (n : ℕ) :
    sturmPair (2 * B * Real.cos φ) B n =
      (B^n * Real.sin ((n+1:ℕ) * φ) / Real.sin φ,
       B^(n+1) * Real.sin ((n+2:ℕ) * φ) / Real.sin φ) := by
  induction n with
  | zero =>
    simp [sturmPair,Real.sin_two_mul, hs]
    field_simp
  | succ n ih =>
    rw [sturmPair,ih]
    apply Prod.ext
    · rfl
    · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have h : Real.sin (((n:ℝ)+1+2)*φ) =
          2 * Real.cos φ * Real.sin (((n:ℝ)+2)*φ) - Real.sin (((n:ℝ)+1)*φ) := by
        rw [show ((n:ℝ)+1+2)*φ = ((n:ℝ)+2)*φ+φ by ring,
            show ((n:ℝ)+1)*φ = ((n:ℝ)+2)*φ-φ by ring,Real.sin_add,Real.sin_sub]
        ring
      rw [h, pow_succ B (n+1)]
      ring

private theorem floor_step (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) (k : ℕ) :
    let a := ⌊(k:ℝ)*t⌋₊
    let b := ⌊((k:ℝ)+1)*t⌋₊
    b = a ∨ b = a+1 := by
  dsimp only
  have ha : 0 ≤ (k:ℝ)*t := mul_nonneg (by positivity) ht
  have hab : (k:ℝ)*t ≤ ((k:ℝ)+1)*t := by nlinarith
  have hle := Nat.floor_mono hab
  have hlt : ⌊((k:ℝ)+1)*t⌋₊ < ⌊(k:ℝ)*t⌋₊+2 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith [Nat.lt_floor_add_one ((k:ℝ)*t)]
  omega

private theorem sin_factor (v : ℝ) (hv : 0 ≤ v) (hn : Real.sin (v * Real.pi) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Real.sin (v*Real.pi) = (-1:ℝ)^⌊v⌋₊ * c := by
  let k := ⌊v⌋₊
  let f := (v-(k:ℝ))*Real.pi
  have hf0 : 0 ≤ f := mul_nonneg (sub_nonneg.mpr (Nat.floor_le hv)) Real.pi_pos.le
  have hf1 : f < Real.pi := by
    have hh := Nat.lt_floor_add_one v
    dsimp [f,k]
    nlinarith [mul_pos (show 0 < (⌊v⌋₊:ℝ)+1-v by linarith) Real.pi_pos]
  have he : Real.sin (v*Real.pi) = (-1:ℝ)^k * Real.sin f := by
    rw [show v*Real.pi = f + k*Real.pi by dsimp [f]; ring,Real.sin_add_nat_mul_pi]
  have hfp : 0 < f := by
    by_contra! hh
    have hzero : f = 0 := le_antisymm hh hf0
    exact hn (by rw [he,hzero,Real.sin_zero,mul_zero])
  exact ⟨_, Real.sin_pos_of_pos_of_lt_pi hfp hf1, he⟩

private theorem change_step (t : ℝ) (ht : 0 ≤ t) (h1 : t < 1) (k : ℕ)
    (hn₁ : Real.sin (((k:ℝ)*t)*Real.pi) ≠ 0)
    (hn₂ : Real.sin ((((k:ℝ)+1)*t)*Real.pi) ≠ 0) :
    (if Real.sin (((k:ℝ)*t)*Real.pi) * Real.sin ((((k:ℝ)+1)*t)*Real.pi) < 0 then 1 else 0)
      = ⌊((k:ℝ)+1)*t⌋₊ - ⌊(k:ℝ)*t⌋₊ := by
  obtain ⟨u,hu,hu'⟩ := sin_factor _ (by positivity) hn₁
  obtain ⟨v,hv,hv'⟩ := sin_factor _ (by positivity) hn₂
  rw [hu',hv']
  rcases floor_step t ht h1 k with he | he
  · rw [he, Nat.sub_self, mul_mul_mul_comm, ← pow_add]
    have hpow : (-1:ℝ)^(⌊(k:ℝ)*t⌋₊+⌊(k:ℝ)*t⌋₊) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow,one_mul,ite_eq_right (not_lt_of_ge (mul_nonneg hu.le hv.le))]
  · rw [he, Nat.add_sub_cancel_left, pow_succ, show
      (-1:ℝ)^⌊(k:ℝ)*t⌋₊ * u * ((-1)^⌊(k:ℝ)*t⌋₊ * -1 * v) =
      (-1)^(⌊(k:ℝ)*t⌋₊+⌊(k:ℝ)*t⌋₊) * (-(u*v)) by rw [pow_add]; ring]
    have hpow : (-1:ℝ)^(⌊(k:ℝ)*t⌋₊+⌊(k:ℝ)*t⌋₊) = 1 := by
      rw [← two_mul,pow_mul]; norm_num
    rw [hpow,one_mul,ite_eq_left (neg_lt_zero.mpr (mul_pos hu hv))]

theorem angle_variations_floor (φ B : ℝ) (hφ : 0 < φ) (hπ : φ < Real.pi) (hB : 0 < B)
    (hn : ∀ n : ℕ, (sturmPair (2*B*Real.cos φ) B n).1 ≠ 0) (n : ℕ) :
    variations (fun j => (sturmPair (2*B*Real.cos φ) B j).1) n =
      ⌊((n:ℝ)+1) * (φ / Real.pi)⌋₊ := by
  have ht : 0 ≤ φ / Real.pi := div_nonneg hφ.le Real.pi_pos.le
  have h1 : φ / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hπ
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ hπ
  induction n with
  | zero =>
    simp only [variations,Nat.cast_zero,zero_add,one_mul]
    exact (Nat.floor_eq_zero.mpr h1).symm
  | succ n ih =>
    rw [variations, ih]
    let t := φ / Real.pi
    have hr (m : ℕ) : (sturmPair (2*B*Real.cos φ) B m).1 =
        (B^m / Real.sin φ) * Real.sin (((m:ℝ)+1)*t*Real.pi) := by
      rw [sturm_sine φ B hs.ne' m]
      simp only [Nat.cast_add,Nat.cast_one]
      have hπ0 := Real.pi_pos.ne'
      dsimp [t]
      field_simp
    rw [hr n,hr (n+1)]
    rw [mul_mul_mul_comm]
    have hpos : 0 < (B^n / Real.sin φ) * (B^(n+1) / Real.sin φ) := by positivity
    have hm (x : ℝ) : ((B^n / Real.sin φ) * (B^(n+1) / Real.sin φ))*x < 0 ↔ x < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hpos : _ * x < _ * 0 ↔ x < 0)
    simp only [hm]
    have hnn (m : ℕ) : Real.sin (((m:ℝ)+1)*t*Real.pi) ≠ 0 := by
      intro hz
      exact hn m (by rw [hr m,hz,mul_zero])
    have hc := change_step t ht h1 (n+1) (by exact_mod_cast hnn n) (hnn (n+1))
    have hac : ((n+1:ℕ):ℝ) = (n:ℝ)+1 := by push_cast; rfl
    rw [hac] at hc
    change ⌊((n:ℝ)+1)*t⌋₊ +
        (if Real.sin (((n:ℝ)+1)*t*Real.pi) * Real.sin ((((n+1:ℕ):ℝ)+1)*t*Real.pi) < 0 then 1 else 0)
      = ⌊(((n+1:ℕ):ℝ)+1)*t⌋₊
    rw [hac,hc]
    have hle : ⌊((n:ℝ)+1)*t⌋₊ ≤ ⌊((n:ℝ)+1+1)*t⌋₊ := Nat.floor_mono (by nlinarith)
    omega

theorem angle_variations_iff (φ B : ℝ) (hφ : 0 < φ) (hπ : φ < Real.pi) (hB : 0 < B)
    (hn : ∀ n : ℕ, (sturmPair (2*B*Real.cos φ) B n).1 ≠ 0) (n k : ℕ) :
    variations (fun j => (sturmPair (2*B*Real.cos φ) B j).1) n < k ↔
      φ / Real.pi < (k:ℝ) / ((n:ℝ)+1) := by
  rw [angle_variations_floor φ B hφ hπ hB hn n, Nat.floor_lt (by positivity),
    lt_div_iff₀ (by positivity), mul_comm]

end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.sturm_sine
#print axioms CNNA.FoilClassical.angle_variations_floor
#print axioms CNNA.FoilClassical.angle_variations_iff
