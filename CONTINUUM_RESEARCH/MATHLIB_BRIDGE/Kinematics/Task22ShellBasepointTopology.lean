import Kinematics.CompatibilityImports
import Kinematics.Task22ShellMetricAction

/-!
# Task 22, §§7–8 : the basepoint formulas at `e = 1_𝒮`

Everything here is derived from the already existing spin-factor representation
`𝒮 = ℝ × (Fin 3 → ℝ)`, `N(x) = x₀² - ⟪x⃗,x⃗⟫`, `B(x,y) = x₀y₀ - ⟪x⃗,y⃗⟫`.  No hyperboloid
coordinates are imported.

## §7 — the basepoint pairing

For `y = (t,u) ∈ 𝓗`:

* `B(e,y) = t`                              (`Task22.BS_sOne_left`);
* `t² - ‖u‖² = 1` with `‖u‖² = ⟪u,u⟫ = Task9.sip u u`  (`Task22.sip_self_eq`), hence `t ≥ 1`;
* `δ(e,y) = arcosh t` and `t = cosh δ(e,y)`  (`Task22.shellSep_sOne`,
  `Task22.fst_eq_cosh_shellSep_sOne`).

## §8 — ambient distance from the basepoint

The ambient norm that Lean attaches to `𝒮 = ℝ × (Fin 3 → ℝ)` is the **product (sup) norm**
`‖z‖ = max |z₀| (max_i |z⃗ i|)`, *not* the Euclidean norm; this instance is the canonical
one recorded in `Task11.Topology` and is not modified here.  The Euclidean quantity

`E(z) := z₀² + ⟪z⃗,z⃗⟫`

satisfies the two-sided comparison `‖z‖² ≤ E(z) ≤ 4‖z‖²`, and on the shell

`E(y - e) = (t-1)² + ‖u‖² = 2t(t-1) = 2 cosh δ(e,y) (cosh δ(e,y) - 1)`.

Hence the announced identity of §8 holds verbatim for the Euclidean quantity, and the
corresponding two-sided estimates hold for the Lean product norm.  That is all the topology
comparison needs.
-/

noncomputable section

namespace Task22

open Task9 Task10 Task11 Task21

/-! ## §7 : the basepoint formulas -/

/-- **§7.**  `B(e,y) = t`, the time component: the basepoint pairing is the first
coordinate. -/
theorem BS_sOne_left (y : Spin) : BS sOne y = y.1 := by
  rw [BS_eq]
  show 1 * y.1 - sip 0 y.2 = y.1
  simp [sip]

/-- The shell equation in coordinates: `‖u‖² = t² - 1` for the *existing* spatial
Euclidean form `⟪·,·⟫ = Task9.sip`. -/
theorem sip_self_eq {y : Spin} (hy : y ∈ Shell) : sip y.2 y.2 = y.1 ^ 2 - 1 := by
  rw [mem_shell_iff] at hy
  linarith [hy.2]

/-- **§7.**  `t ≥ 1` on the shell (recorded in Task 21 and reused). -/
theorem fst_ge_one {y : Spin} (hy : y ∈ Shell) : 1 ≤ y.1 := shell_fst_ge_one hy

/-- **§7 (key local formula).**  `δ(e,y) = arcosh t`. -/
theorem shellSep_sOne (y : Spin) : shellSep sOne y = Real.arcosh y.1 := by
  rw [shellSep, BS_sOne_left]

/-- **§7.**  The inverse form of the key local formula: `t = cosh δ(e,y)`. -/
theorem fst_eq_cosh_shellSep_sOne {y : Spin} (hy : y ∈ Shell) :
    y.1 = Real.cosh (shellSep sOne y) := by
  rw [shellSep_sOne, Real.cosh_arcosh (fst_ge_one hy)]

/-! ## §8 : the ambient norm and the Euclidean comparison quantity -/

/-- The Euclidean square of a carrier vector, written with the *existing* spatial form. -/
def euclidSq (z : Spin) : ℝ := z.1 ^ 2 + sip z.2 z.2

theorem euclidSq_nonneg (z : Spin) : 0 ≤ euclidSq z := by
  have := sip_self_nonneg z.2
  have := sq_nonneg z.1
  simp only [euclidSq]; linarith

/-- Each spatial coordinate is dominated by the ambient (sup) norm. -/
theorem sq_coord_le_norm_sq (z : Spin) (i : Fin 3) : (z.2 i) ^ 2 ≤ ‖z‖ ^ 2 := by
  have h1 : |z.2 i| ≤ ‖z.2‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm z.2 i)
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 : |z.2 i| ≤ ‖z‖ := le_trans h1 h2
  have h4 : (z.2 i) ^ 2 = |z.2 i| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (z.2 i)]

theorem sq_fst_le_norm_sq (z : Spin) : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by
  have h1 : |z.1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le z
  have h4 : z.1 ^ 2 = |z.1| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg z.1]

/-- **§8 (upper comparison).**  `‖z‖² ≤ E(z)`: the sup norm is dominated by the Euclidean
quantity. -/
theorem norm_sq_le_euclidSq (z : Spin) : ‖z‖ ^ 2 ≤ euclidSq z := by
  have hsip : sip z.2 z.2 = (z.2 0) ^ 2 + (z.2 1) ^ 2 + (z.2 2) ^ 2 := by
    simp only [sip]; ring
  have hnorm : ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z
  have hcase : ‖z‖ = ‖z.1‖ ∨ ‖z‖ = ‖z.2‖ := by
    rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (by rw [hnorm, h])
    · exact Or.inr (by rw [hnorm, h])
  have hpi : ∃ i : Fin 3, ‖z.2‖ = |z.2 i| := by
    obtain ⟨i, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i => |z.2 i|) ⟨0, Finset.mem_univ 0⟩
    refine ⟨i, le_antisymm ?_ ?_⟩
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
      simpa [Real.norm_eq_abs] using hi.2 j (Finset.mem_univ j)
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm z.2 i
  rcases hcase with h | h
  · have : ‖z‖ ^ 2 = z.1 ^ 2 := by
      rw [h, Real.norm_eq_abs, sq_abs]
    rw [this, euclidSq]
    linarith [sip_self_nonneg z.2]
  · obtain ⟨i, hi⟩ := hpi
    have hz : ‖z‖ ^ 2 = (z.2 i) ^ 2 := by rw [h, hi, sq_abs]
    rw [hz, euclidSq, hsip]
    have h0 := sq_nonneg (z.2 0)
    have h1 := sq_nonneg (z.2 1)
    have h2 := sq_nonneg (z.2 2)
    have hf := sq_nonneg z.1
    fin_cases i <;> simp_all <;> linarith

/-- **§8 (lower comparison).**  `E(z) ≤ 4‖z‖²`. -/
theorem euclidSq_le_four_norm_sq (z : Spin) : euclidSq z ≤ 4 * ‖z‖ ^ 2 := by
  have hsip : sip z.2 z.2 = (z.2 0) ^ 2 + (z.2 1) ^ 2 + (z.2 2) ^ 2 := by
    simp only [sip]; ring
  have h0 := sq_coord_le_norm_sq z 0
  have h1 := sq_coord_le_norm_sq z 1
  have h2 := sq_coord_le_norm_sq z 2
  have hf := sq_fst_le_norm_sq z
  simp only [euclidSq, hsip]
  linarith

/-- **§8 (basepoint identity).**  `E(y - e) = (t-1)² + ‖u‖² = 2t(t-1)`. -/
theorem euclidSq_sub_sOne {y : Spin} (hy : y ∈ Shell) :
    euclidSq (y - sOne) = 2 * y.1 * (y.1 - 1) := by
  have hfst : (y - sOne).1 = y.1 - 1 := rfl
  have hsnd : (y - sOne).2 = y.2 := by
    show y.2 - (0 : Fin 3 → ℝ) = y.2
    simp
  rw [euclidSq, hfst, hsnd, sip_self_eq hy]
  ring

/-- **§8 (basepoint identity, metric form).**  `E(y-e) = 2 cosh δ(e,y)(cosh δ(e,y) - 1)`. -/
theorem euclidSq_sub_sOne_cosh {y : Spin} (hy : y ∈ Shell) :
    euclidSq (y - sOne)
      = 2 * Real.cosh (shellSep sOne y) * (Real.cosh (shellSep sOne y) - 1) := by
  rw [euclidSq_sub_sOne hy, ← fst_eq_cosh_shellSep_sOne hy]

/-- **§8 (two-sided estimate, ambient sup norm).**  The ambient distance from the basepoint
is squeezed by the `δ`-modulus `2 cosh δ (cosh δ - 1)`. -/
theorem norm_sub_sOne_two_sided {y : Spin} (hy : y ∈ Shell) :
    ‖y - sOne‖ ^ 2 ≤ 2 * Real.cosh (shellSep sOne y) * (Real.cosh (shellSep sOne y) - 1) ∧
      2 * Real.cosh (shellSep sOne y) * (Real.cosh (shellSep sOne y) - 1)
        ≤ 4 * ‖y - sOne‖ ^ 2 := by
  constructor
  · rw [← euclidSq_sub_sOne_cosh hy]; exact norm_sq_le_euclidSq _
  · rw [← euclidSq_sub_sOne_cosh hy]; exact euclidSq_le_four_norm_sq _

/-- **F1 (recorded).**  The ambient distance and `δ` are *not* claimed equal; here is an
explicit shell pair where they differ. -/
theorem ambient_dist_ne_shellSep :
    ∃ x y : Spin, x ∈ Shell ∧ y ∈ Shell ∧ ‖x - y‖ ≠ shellSep x y := by
  refine ⟨sOne, rapidityPoint 1, one_mem_shell, rapidityPoint_mem_shell 1, ?_⟩
  have hsep : shellSep sOne (rapidityPoint 1) = 1 := by
    have h := rapidity_shellSep 0 1
    rw [rapidityPoint_zero] at h
    simpa using h
  rw [hsep]
  have hcoord : (sOne - rapidityPoint 1).2 0 = -Real.sinh 1 := by
    show (0 : ℝ) - Real.sinh 1 = -Real.sinh 1
    ring
  have hle : Real.sinh 1 ≤ ‖sOne - rapidityPoint 1‖ := by
    have h1 : |(sOne - rapidityPoint 1).2 0| ≤ ‖(sOne - rapidityPoint 1).2‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (sOne - rapidityPoint 1).2 0
    have h2 : ‖(sOne - rapidityPoint 1).2‖ ≤ ‖sOne - rapidityPoint 1‖ :=
      norm_snd_le _
    have h3 : |(sOne - rapidityPoint 1).2 0| = Real.sinh 1 := by
      rw [hcoord, abs_neg, abs_of_nonneg (Real.sinh_nonneg_iff.2 zero_le_one)]
    linarith [h1, h2, h3.symm.le, h3.le]
  have hgt : (1 : ℝ) < Real.sinh 1 := Real.self_lt_sinh_iff.2 zero_lt_one
  intro hcon
  rw [hcon] at hle
  linarith

end Task22
