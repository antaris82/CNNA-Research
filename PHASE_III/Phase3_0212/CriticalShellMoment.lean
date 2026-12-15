import Rootless_Global.G727HaarCriticalJumpMoment
-- CL-34 (claim 7378af30301b4652b98cdcf4c6fb5ffa): accepted candidate CriticalShellMoment.lean, body verbatim; integrated as native module Phase3_0212.CriticalShellMoment.

/-!
# CL-34 (P30): critical shell sum, exact remainder and moment threshold

On top of G727 (`r187CriticalShellMoment`, the critical shell `d J_k` mass of common depth `k`
in the uniform `q`-boundary sector measure, and its scaled identity `r187CriticalShell_scaled`):

* `c34ShellSum q N` is the partial sum `S_N` of the first `N` critical shells, and
  `c34_scaledSum_eq` links it to G727's `r187CriticalShellScaledSum`.
* `c34_shell_sum_exact`: the exact closed form with remainder, in cleared form
  `(Q+1)^2 Q S_N + Q^2 (Q-1) W_N^2 = N (Q+1)(Q-1)^2 Q + Q^2 (Q-1)` with `Q = q` and
  `W_N = q^-N`; equivalently `S_N = N (q-1)^2/(q+1) + q(q-1)/(q+1)^2 (1 - q^-2N)`
  (`c34_shell_sum_closed`, with field inverses).
* Moment threshold with a geometric weight `r` (the factor `q^-(alpha-1)` of the moment of
  order `alpha`; the real exponent itself is outside the native statement):
  `c34_weighted_bounded` (`0 <= r < 1`: partial sums uniformly bounded),
  `c34_weighted_lower` and `c34_weighted_unbounded` (`1 <= r`: linear lower bound and
  unbounded partial sums via the explicit Archimedean bound), and `c34_weighted_threshold`
  (bounded iff `r < 1`). Integer instances: `c34_integer_alpha_above` (`alpha = m + 2`,
  `r = q^-(m+1)`) and `c34_integer_alpha_below` (`alpha = 1 - j`, `r = q^j`).

Scope: `q >= 2` (as `1 < natCast q`), fixed-point jump intensity moments in the chosen
ultrametric and uniform boundary measure; no time-displacement moment, no process derivation.
-/

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

/-! ## Finite partial sums and telescoping -/

/-- Partial sum of a sequence over the first `N` shells. -/
def c34Sum (f : TreeN → QStar) : TreeN → QStar
  | [] => 𝟘
  | _ :: n => c34Sum f n + f n

/-- Natural powers of a field element. -/
def c34Pow (r : QStar) : TreeN → QStar
  | [] => 𝟙
  | _ :: k => c34Pow r k * r

theorem c34_sum_mul_left (a : QStar) (f : TreeN → QStar) (N : TreeN) :
    c34Sum (fun k => a * f k) N = a * c34Sum f N := by
  induction N with
  | nil => exact (mul_zero a).symm
  | cons d n ih =>
    change c34Sum (fun k => a * f k) n + a * f n = a * (c34Sum f n + f n)
    rw [ih, left_distrib]

/-- Telescoping: a one-step balance `f k + g (k+1) = c + g k` sums to
`Σ_{k<N} f k + g N = N c + g 0`. -/
theorem c34_telescope (f g : TreeN → QStar) (c : QStar)
    (h : ∀ k, f k + g (TreeN.succ k) = c + g k) (N : TreeN) :
    c34Sum f N + g N = natCast N * c + g [] := by
  induction N with
  | nil =>
    change 𝟘 + g [] = 𝟘 * c + g []
    rw [zero_mul]
  | cons d n ih =>
    cases d
    change (c34Sum f n + f n) + g (TreeN.succ n) = (𝟙 + natCast n) * c + g []
    rw [add_assoc, h n, add_left_comm, ih, right_distrib, one_mul, add_assoc]

/-! ## Order helpers -/

private theorem c34_le_of_mul_le_left {a x y : QStar} (ha : 𝟘 < a) (h : a * x ≤ a * y) :
    x ≤ y := by
  have ha0 : a ≠ 𝟘 := ne_zero_of_pos ha
  have h2 := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos ha)) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_self ha0, one_mul, one_mul] at h2

private theorem c34_lt_of_mul_lt_left {a x y : QStar} (ha : 𝟘 ≤ a) (h : a * x < a * y) :
    x < y :=
  fun hyx => h (mul_le_mul_of_nonneg_left ha hyx)

private theorem c34_mul_lt_mul_right {a x y : QStar} (ha : 𝟘 < a) (h : x < y) :
    x * a < y * a := by
  intro hyx
  rw [mul_comm y a, mul_comm x a] at hyx
  exact h (c34_le_of_mul_le_left ha hyx)

theorem c34_pow_nonneg {r : QStar} (hr : 𝟘 ≤ r) (k : TreeN) : 𝟘 ≤ c34Pow r k := by
  induction k with
  | nil => exact le_of_lt zero_lt_one
  | cons d k ih => exact mul_nonneg ih hr

theorem c34_one_le_pow {r : QStar} (hr : 𝟙 ≤ r) (k : TreeN) : 𝟙 ≤ c34Pow r k := by
  induction k with
  | nil => exact le_refl _
  | cons d k ih =>
    change 𝟙 ≤ c34Pow r k * r
    have h := mul_le_mul (le_of_lt zero_lt_one) ih (le_of_lt zero_lt_one) hr
    rwa [one_mul] at h

/-- Geometric telescoping: `(1-r) Σ_{k<N} r^k + r^N = 1`. -/
theorem c34_geometric (r : QStar) (N : TreeN) :
    c34Sum (fun k => (𝟙 + -r) * c34Pow r k) N + c34Pow r N = 𝟙 := by
  have h := c34_telescope (fun k => (𝟙 + -r) * c34Pow r k) (c34Pow r) 𝟘 (fun k => by
    change (𝟙 + -r) * c34Pow r k + c34Pow r k * r = 𝟘 + c34Pow r k
    rw [sub_mul, one_mul, mul_comm r, add_assoc, add_comm (-(c34Pow r k * r)), add_neg_cancel,
      add_zero, add_comm, add_zero]) N
  rw [h, mul_zero, add_comm, add_zero]
  rfl

/-! ## The sector weight and the critical shell -/

section Shell

variable (q : TreeN) (hq : (𝟙 : QStar) < natCast q)
include hq

private theorem c34_Q_pos : (𝟘 : QStar) < natCast q := lt_trans zero_lt_one hq

omit hq in
theorem c34_weight_zero : omegaSectorCylinderWeight q [] = 𝟙 := inv_one

theorem c34_weight_le_one (k : TreeN) : omegaSectorCylinderWeight q k ≤ 𝟙 := by
  induction k with
  | nil => exact le_of_eq (c34_weight_zero q)
  | cons d k ih =>
    cases d
    have hstep := omegaSectorCylinderWeight_step q (c34_Q_pos q hq) k
    have hW := omegaSectorCylinderWeight_nonneg q (c34_Q_pos q hq) (TreeN.succ k)
    have h1 := mul_le_mul_of_nonneg_right hW (le_of_lt hq)
    rw [one_mul, hstep] at h1
    exact le_trans h1 ih

/-- For `m >= 0`, the weight `q^-(m+1)` is strictly below one. -/
theorem c34_weight_succ_lt_one (m : TreeN) : omegaSectorCylinderWeight q (TreeN.succ m) < 𝟙 := by
  have hstep := omegaSectorCylinderWeight_step q (c34_Q_pos q hq) m
  have hW := omegaSectorCylinderWeight_pos q (c34_Q_pos q hq) (TreeN.succ m)
  have h1 : 𝟙 * omegaSectorCylinderWeight q (TreeN.succ m) <
      natCast q * omegaSectorCylinderWeight q (TreeN.succ m) := c34_mul_lt_mul_right hW hq
  rw [one_mul, hstep] at h1
  exact lt_of_lt_of_le h1 (c34_weight_le_one q hq m)

omit hq in
private theorem c34_sq_balance :
    (natCast q + 𝟙) * (natCast q + -𝟙) + 𝟙 = natCast q * (natCast q : QStar) := by
  rw [right_distrib, one_mul, mul_sub, mul_one, add_assoc, sub_add_cancel', add_assoc,
    add_comm (-(natCast q : QStar)) (natCast q), add_neg_cancel, add_zero]

/-- Upper bound for one critical shell: `q M_k <= (q-1)^2`. -/
theorem c34_moment_upper (k : TreeN) :
    natCast q * r187CriticalShellMoment q k ≤ (natCast q + -𝟙) * (natCast q + -𝟙) := by
  have hQ1 : (𝟘 : QStar) < natCast q + 𝟙 :=
    lt_trans (c34_Q_pos q hq) (lt_add_of_pos_right zero_lt_one)
  apply c34_le_of_mul_le_left hQ1
  rw [r187CriticalShell_scaled q k (c34_Q_pos q hq), mul_comm (natCast q + 𝟙)]
  have hW := omegaSectorCylinderWeight_nonneg q (c34_Q_pos q hq) k
  have h := mul_le_mul hW (c34_weight_le_one q hq k) hW (c34_weight_le_one q hq k)
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_left (mul_self_nonneg _) (add_le_add_left _ h)

/-- Lower bound for one critical shell: `(q-1)^2 <= (q+1) M_k`. -/
theorem c34_moment_lower (k : TreeN) :
    (natCast q + -𝟙) * (natCast q + -𝟙) ≤ (natCast q + 𝟙) * r187CriticalShellMoment q k := by
  apply c34_le_of_mul_le_left (c34_Q_pos q hq)
  rw [mul_comm (natCast q : QStar), mul_left_comm (natCast q : QStar)]
  exact r187CriticalShell_scaled_lower q k (c34_Q_pos q hq)

theorem c34_moment_nonneg (k : TreeN) : (𝟘 : QStar) ≤ r187CriticalShellMoment q k := by
  have hQ1 : (𝟘 : QStar) < natCast q + 𝟙 :=
    lt_trans (c34_Q_pos q hq) (lt_add_of_pos_right zero_lt_one)
  apply c34_le_of_mul_le_left hQ1
  rw [mul_zero]
  exact le_trans (mul_self_nonneg _) (c34_moment_lower q hq k)

end Shell

/-! ## Exact critical shell sum -/

/-- `S_N`: the sum of the first `N` critical shells. -/
def c34ShellSum (q : TreeN) : TreeN → QStar := c34Sum (r187CriticalShellMoment q)

/-- Link to G727's scaled sum `Σ_{k<N} (q+1) q M_k`. -/
theorem c34_scaledSum_eq (q N : TreeN) :
    r187CriticalShellScaledSum q N = (natCast q + 𝟙) * (natCast q * c34ShellSum q N) := by
  induction N with
  | nil =>
    change (𝟘 : QStar) = _ * (_ * 𝟘)
    rw [mul_zero, mul_zero]
  | cons d n ih =>
    change r187CriticalShellScaledSum q n + (natCast q + 𝟙) * (natCast q * r187CriticalShellMoment q n) =
      (natCast q + 𝟙) * (natCast q * (c34ShellSum q n + r187CriticalShellMoment q n))
    rw [ih, left_distrib (natCast q : QStar), left_distrib (natCast q + 𝟙)]

/-- One-step balance behind the exact sum. -/
private theorem c34_step_balance (Q A w : QStar) (hQA : (Q + 𝟙) * A + 𝟙 = Q * Q) :
    (Q + 𝟙) * ((A * A) * (Q + (Q * w) * (Q * w))) + (Q * Q) * (A * (w * w)) =
      (Q + 𝟙) * ((A * A) * Q) + (Q * Q) * (A * ((Q * w) * (Q * w))) := by
  rw [left_distrib (A * A) Q, left_distrib (Q + 𝟙), add_assoc, mul_mul_mul_comm Q w Q w]
  apply congrArg ((Q + 𝟙) * ((A * A) * Q) + ·)
  have e1 : (Q + 𝟙) * ((A * A) * ((Q * Q) * (w * w))) =
      ((Q * Q) * (A * (w * w))) * ((Q + 𝟙) * A) := by
    simp only [mul_comm, mul_left_comm]
  have e2 : (Q * Q) * (A * ((Q * Q) * (w * w))) = ((Q * Q) * (A * (w * w))) * (Q * Q) := by
    simp only [mul_comm, mul_left_comm]
  rw [e1, e2, ← hQA, left_distrib, mul_one]

/-- **Exact critical shell sum with remainder** (cleared form):
`(q+1)^2 q S_N + q^2 (q-1) W_N^2 = N (q+1)(q-1)^2 q + q^2 (q-1)`, `W_N = q^-N`. -/
theorem c34_shell_sum_exact (q : TreeN) (hq : (𝟙 : QStar) < natCast q) (N : TreeN) :
    (natCast q + 𝟙) * ((natCast q + 𝟙) * (natCast q * c34ShellSum q N)) +
        (natCast q * natCast q) * ((natCast q + -𝟙) *
          (omegaSectorCylinderWeight q N * omegaSectorCylinderWeight q N)) =
      natCast N * ((natCast q + 𝟙) * (((natCast q + -𝟙) * (natCast q + -𝟙)) * natCast q)) +
        (natCast q * natCast q) * (natCast q + -𝟙) := by
  have hQ := c34_Q_pos q hq
  have h := c34_telescope
    (fun k => (natCast q + 𝟙) * ((natCast q + 𝟙) * (natCast q * r187CriticalShellMoment q k)))
    (fun k => (natCast q * natCast q) * ((natCast q + -𝟙) *
      (omegaSectorCylinderWeight q k * omegaSectorCylinderWeight q k)))
    ((natCast q + 𝟙) * (((natCast q + -𝟙) * (natCast q + -𝟙)) * natCast q))
    (fun k => by
      change (natCast q + 𝟙) * ((natCast q + 𝟙) * (natCast q * r187CriticalShellMoment q k)) +
          (natCast q * natCast q) * ((natCast q + -𝟙) *
            (omegaSectorCylinderWeight q (TreeN.succ k) * omegaSectorCylinderWeight q (TreeN.succ k))) =
        _ + (natCast q * natCast q) * ((natCast q + -𝟙) *
            (omegaSectorCylinderWeight q k * omegaSectorCylinderWeight q k))
      rw [r187CriticalShell_scaled q k hQ, ← omegaSectorCylinderWeight_step q hQ k]
      exact c34_step_balance _ _ _ (c34_sq_balance q)) N
  rw [c34_sum_mul_left, c34_sum_mul_left, c34_sum_mul_left, c34_weight_zero q, mul_one,
    mul_one] at h
  exact h

private theorem c34_closed_alg (Q B A n S V : QStar) (hB : B ≠ 𝟘) (hQ : Q ≠ 𝟘)
    (h : B * (B * (Q * S)) + (Q * Q) * (A * V) = n * (B * ((A * A) * Q)) + (Q * Q) * A) :
    S = n * ((A * A) * inv B) + ((Q * A) * inv (B * B)) * (𝟙 + -V) := by
  have hBB : B * B ≠ 𝟘 := mul_ne_zero' hB hB
  apply mul_left_cancel' (mul_ne_zero' hB (mul_ne_zero' hB hQ))
  have hX : B * (B * (Q * S)) = n * (B * ((A * A) * Q)) + (Q * Q) * (A * (𝟙 + -V)) := by
    rw [mul_sub A 𝟙 V, mul_one, mul_sub (Q * Q) A (A * V), ← add_assoc, ← h, add_assoc,
      add_neg_cancel, add_zero]
  have e0 : B * (B * Q) * S = B * (B * (Q * S)) := by simp only [mul_assoc]
  rw [e0, hX, left_distrib (B * (B * Q))]
  congr 1
  · have e1 : B * (B * Q) * (n * ((A * A) * inv B)) = (n * (B * ((A * A) * Q))) * (B * inv B) := by
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [e1, mul_inv_self hB, mul_one]
  · have e2 : B * (B * Q) * (((Q * A) * inv (B * B)) * (𝟙 + -V)) =
        ((Q * Q) * (A * (𝟙 + -V))) * ((B * B) * inv (B * B)) := by
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [e2, mul_inv_self hBB, mul_one]

/-- The closed form with field inverses:
`S_N = N (q-1)^2/(q+1) + q(q-1)/(q+1)^2 (1 - q^-2N)`. -/
theorem c34_shell_sum_closed (q : TreeN) (hq : (𝟙 : QStar) < natCast q) (N : TreeN) :
    c34ShellSum q N =
      natCast N * (((natCast q + -𝟙) * (natCast q + -𝟙)) * inv (natCast q + 𝟙)) +
        ((natCast q * (natCast q + -𝟙)) * inv ((natCast q + 𝟙) * (natCast q + 𝟙))) *
          (𝟙 + -(omegaSectorCylinderWeight q N * omegaSectorCylinderWeight q N)) := by
  have hQ := c34_Q_pos q hq
  have hQ1 : (𝟘 : QStar) < natCast q + 𝟙 := lt_trans hQ (lt_add_of_pos_right zero_lt_one)
  exact c34_closed_alg _ _ _ _ _ _ (ne_zero_of_pos hQ1) (ne_zero_of_pos hQ)
    (c34_shell_sum_exact q hq N)

/-! ## Moments of order alpha: geometric weight threshold -/

/-- Weighted partial sum `Σ_{k<N} r^k M_k`; with `r = q^-(alpha-1)` this is the partial
`alpha`-moment of the critical jump intensity over the first `N` shells. -/
def c34WeightedSum (q : TreeN) (r : QStar) : TreeN → QStar :=
  c34Sum (fun k => c34Pow r k * r187CriticalShellMoment q k)

section Threshold

variable (q : TreeN) (hq : (𝟙 : QStar) < natCast q)
include hq

private theorem c34_weighted_le_geom {r : QStar} (hr : 𝟘 ≤ r) (N : TreeN) :
    natCast q * c34WeightedSum q r N ≤
      ((natCast q + -𝟙) * (natCast q + -𝟙)) * c34Sum (c34Pow r) N := by
  induction N with
  | nil =>
    change natCast q * (𝟘 : QStar) ≤ _ * 𝟘
    rw [mul_zero, mul_zero]
    exact le_refl _
  | cons d n ih =>
    change natCast q * (c34WeightedSum q r n + c34Pow r n * r187CriticalShellMoment q n) ≤
      ((natCast q + -𝟙) * (natCast q + -𝟙)) * (c34Sum (c34Pow r) n + c34Pow r n)
    rw [left_distrib, left_distrib]
    apply add_le_add ih
    rw [mul_left_comm, mul_comm _ (c34Pow r n)]
    exact mul_le_mul_of_nonneg_left (c34_pow_nonneg hr n) (c34_moment_upper q hq n)

/-- **Upper threshold side**: for `0 <= r <= 1`, `(1-r) q Σ_{k<N} r^k M_k <= (q-1)^2`
for every `N`. -/
theorem c34_weighted_upper {r : QStar} (hr0 : 𝟘 ≤ r) (hr1 : r ≤ 𝟙) (N : TreeN) :
    (𝟙 + -r) * (natCast q * c34WeightedSum q r N) ≤ (natCast q + -𝟙) * (natCast q + -𝟙) := by
  have h1r : (𝟘 : QStar) ≤ 𝟙 + -r := sub_nonneg_of_le hr1
  have hg := c34_geometric r N
  rw [c34_sum_mul_left] at hg
  have hsum : (𝟙 + -r) * c34Sum (c34Pow r) N ≤ 𝟙 := by
    exact le_trans (le_add_of_nonneg_right (c34_pow_nonneg hr0 N)) (le_of_eq hg)
  have h1 := mul_le_mul_of_nonneg_left h1r (c34_weighted_le_geom q hq hr0 N)
  have h2 := mul_le_mul_of_nonneg_left (mul_self_nonneg (natCast q + -𝟙)) hsum
  rw [mul_one] at h2
  rw [mul_left_comm (𝟙 + -r) ((natCast q + -𝟙) * (natCast q + -𝟙))] at h1
  exact le_trans h1 h2

/-- **Finite moment for `r < 1`**: the partial sums are uniformly bounded. -/
theorem c34_weighted_bounded {r : QStar} (hr0 : 𝟘 ≤ r) (hr1 : r < 𝟙) (N : TreeN) :
    c34WeightedSum q r N ≤
      ((natCast q + -𝟙) * (natCast q + -𝟙)) * inv ((𝟙 + -r) * natCast q) := by
  have hpos : (𝟘 : QStar) < (𝟙 + -r) * natCast q := by
    apply mul_pos _ (c34_Q_pos q hq)
    intro h
    apply hr1
    have h2 := add_le_add_right r h
    rwa [zero_add, add_assoc, add_comm (-r) r, add_neg_cancel, add_zero] at h2
  apply le_mul_inv_of_mul_le hpos
  rw [mul_comm, mul_assoc]
  exact c34_weighted_upper q hq hr0 (le_of_lt hr1) N

/-- **Lower threshold side**: for `1 <= r`, `N (q-1)^2 <= (q+1) Σ_{k<N} r^k M_k`. -/
theorem c34_weighted_lower {r : QStar} (hr : 𝟙 ≤ r) (N : TreeN) :
    natCast N * ((natCast q + -𝟙) * (natCast q + -𝟙)) ≤
      (natCast q + 𝟙) * c34WeightedSum q r N := by
  have hQ1 : (𝟘 : QStar) ≤ natCast q + 𝟙 :=
    le_of_lt (lt_trans (c34_Q_pos q hq) (lt_add_of_pos_right zero_lt_one))
  induction N with
  | nil =>
    change (𝟘 : QStar) * _ ≤ _ * 𝟘
    rw [zero_mul, mul_zero]
    exact le_refl _
  | cons d n ih =>
    change (𝟙 + natCast n) * ((natCast q + -𝟙) * (natCast q + -𝟙)) ≤
      (natCast q + 𝟙) * (c34WeightedSum q r n + c34Pow r n * r187CriticalShellMoment q n)
    rw [right_distrib 𝟙 (natCast n), one_mul, left_distrib (natCast q + 𝟙) (c34WeightedSum q r n),
      add_comm ((natCast q + 𝟙) * c34WeightedSum q r n)]
    apply add_le_add _ ih
    apply le_trans (c34_moment_lower q hq n)
    have h := mul_le_mul_of_nonneg_right (c34_moment_nonneg q hq n) (c34_one_le_pow hr n)
    rw [one_mul] at h
    exact mul_le_mul_of_nonneg_left hQ1 h

/-- **Infinite moment for `1 <= r`**: the partial sums exceed every bound. -/
theorem c34_weighted_unbounded {r : QStar} (hr : 𝟙 ≤ r) (C : QStar) :
    ∃ N : TreeN, C < c34WeightedSum q r N := by
  have hQ := c34_Q_pos q hq
  have hA : (𝟘 : QStar) < natCast q + -𝟙 := by
    intro h
    apply hq
    have h2 := add_le_add_right 𝟙 h
    rwa [zero_add, sub_add_cancel'] at h2
  have hP : (𝟘 : QStar) < (natCast q + -𝟙) * (natCast q + -𝟙) := mul_pos hA hA
  let x : QStar := ((natCast q + 𝟙) * C) * inv ((natCast q + -𝟙) * (natCast q + -𝟙))
  refine ⟨TreeN.succ (archBound x), ?_⟩
  have hQ1 : (𝟘 : QStar) ≤ natCast q + 𝟙 :=
    le_of_lt (lt_trans hQ (lt_add_of_pos_right zero_lt_one))
  apply c34_lt_of_mul_lt_left hQ1
  have hx : x < natCast (TreeN.succ (archBound x)) := by
    apply lt_of_le_of_lt (le_archBound x)
    change natCast (archBound x) < 𝟙 + natCast (archBound x)
    rw [add_comm]
    exact lt_add_of_pos_right zero_lt_one
  have h1 := c34_mul_lt_mul_right hP hx
  have hxP : x * ((natCast q + -𝟙) * (natCast q + -𝟙)) = (natCast q + 𝟙) * C := by
    change (((natCast q + 𝟙) * C) * inv ((natCast q + -𝟙) * (natCast q + -𝟙))) *
      ((natCast q + -𝟙) * (natCast q + -𝟙)) = _
    rw [mul_assoc, inv_mul_self (ne_zero_of_pos hP), mul_one]
  rw [hxP] at h1
  exact lt_of_lt_of_le h1 (c34_weighted_lower q hq hr _)

/-- **Threshold**: for `0 <= r`, the weighted partial sums are bounded iff `r < 1`
(with `r = q^-(alpha-1)`: the `alpha`-moment is finite iff `alpha > 1`). -/
theorem c34_weighted_threshold {r : QStar} (hr0 : 𝟘 ≤ r) :
    (∃ B : QStar, ∀ N : TreeN, c34WeightedSum q r N ≤ B) ↔ r < 𝟙 := by
  constructor
  · intro ⟨B, hB⟩
    cases lt_or_le r 𝟙 with
    | inl h => exact h
    | inr h =>
      obtain ⟨N, hN⟩ := c34_weighted_unbounded q hq h B
      exact absurd (hB N) hN
  · intro h
    exact ⟨_, c34_weighted_bounded q hq hr0 h⟩

/-- Integer orders `alpha = m + 2` (`r = q^-(m+1)`): finite moment. -/
theorem c34_integer_alpha_above (m : TreeN) :
    ∃ B : QStar, ∀ N : TreeN,
      c34WeightedSum q (omegaSectorCylinderWeight q (TreeN.succ m)) N ≤ B :=
  (c34_weighted_threshold q hq
    (omegaSectorCylinderWeight_nonneg q (c34_Q_pos q hq) _)).mpr
    (c34_weight_succ_lt_one q hq m)

/-- Integer orders `alpha = 1 - j` (`r = q^j`, including the critical `alpha = 1`):
infinite moment. -/
theorem c34_integer_alpha_below (j : TreeN) (C : QStar) :
    ∃ N : TreeN, C < c34WeightedSum q (c34Pow (natCast q) j) N :=
  c34_weighted_unbounded q hq (c34_one_le_pow (le_of_lt hq) j) C

end Threshold

end Rootless
end LocalStar
