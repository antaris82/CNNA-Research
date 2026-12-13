import Kinematics.Task24AlexandrovOpen

/-!
# Task 24, Branch I (part 2): arbitrarily small intrinsic diamonds

This module contains the central mathematical obligation of Task 24:

* an elementary comparison between the *already existing* product (sup) norm of the
  concrete carrier `Task9.Spin = ℝ × (Fin 3 → ℝ)` and the intrinsic local comparison
  quantity `E(v) = v.1² + sip(v.2, v.2)`, namely `‖v‖² ≤ E v` (no Euclidean norm is
  installed, and Task 22 is not imported);
* the symmetric diamond construction `p = x - δ • sOne`, `q = x + δ • sOne` with
  `δ = ε/2`, its membership statement `x ∈ I⁺(p) ∩ I⁻(q)` and the inclusion
  `I⁺(p) ∩ I⁻(q) ⊆ Metric.ball x ε`;
* the resulting local basis theorem for the canonical carrier topology;
* the reverse topology inclusion.

Everything is derived from the explicit intrinsic estimates; no Lorentzian
strong-causality theory is used.
-/

noncomputable section

namespace Task24

open Task9 Task10 Topology

/-! ## §7a The local comparison quantity and the ambient norm -/

/-- The intrinsic local comparison quantity `E(v) = v.1² + sip(v.2, v.2)`. -/
def Equad (v : Spin) : ℝ := v.1 ^ 2 + sip v.2 v.2

theorem Equad_nonneg (v : Spin) : 0 ≤ Equad v := by
  have := sip_self_nonneg v.2
  have := sq_nonneg v.1
  simp only [Equad]
  linarith

theorem sq_snd_le_sip (v : Spin) (i : Fin 3) : (v.2 i) ^ 2 ≤ sip v.2 v.2 := by
  have h0 := sq_nonneg (v.2 0)
  have h1 := sq_nonneg (v.2 1)
  have h2 := sq_nonneg (v.2 2)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;> simp only [Task9.sip] <;> nlinarith

/-- **§7 (ambient comparison).**  The *already existing* product norm of the concrete
carrier is dominated by the intrinsic comparison quantity.  No new norm is installed. -/
theorem norm_sq_le_Equad (v : Spin) : ‖v‖ ^ 2 ≤ Equad v := by
  have hE : 0 ≤ Equad v := Equad_nonneg v
  have hsip : 0 ≤ sip v.2 v.2 := sip_self_nonneg v.2
  have hfst : ‖v.1‖ ≤ Real.sqrt (Equad v) := by
    have : |v.1| = Real.sqrt (v.1 ^ 2) := (Real.sqrt_sq_eq_abs v.1).symm
    rw [Real.norm_eq_abs, this]
    exact Real.sqrt_le_sqrt (by simp only [Equad]; linarith)
  have hsnd : ‖v.2‖ ≤ Real.sqrt (Equad v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
    have hi : (v.2 i) ^ 2 ≤ Equad v := by
      have := sq_snd_le_sip v i
      have := sq_nonneg v.1
      simp only [Equad]; linarith
    have : |v.2 i| = Real.sqrt ((v.2 i) ^ 2) := (Real.sqrt_sq_eq_abs (v.2 i)).symm
    rw [Real.norm_eq_abs, this]
    exact Real.sqrt_le_sqrt hi
  have hv : ‖v‖ ≤ Real.sqrt (Equad v) := by
    rw [Prod.norm_def]
    exact max_le hfst hsnd
  nlinarith [Real.sq_sqrt hE, norm_nonneg v, Real.sqrt_nonneg (Equad v)]

/-! ## §7b The symmetric diamond -/

theorem smul_sOne_fst (d : ℝ) : (d • (sOne : Spin)).1 = d := by
  simp [Task9.sOne]

theorem smul_sOne_snd (d : ℝ) : (d • (sOne : Spin)).2 = 0 := by
  simp [Task9.sOne]

theorem NS_add_smul_sOne (v : Spin) (d : ℝ) :
    NS (v + d • sOne) = (v.1 + d) ^ 2 - sip v.2 v.2 := by
  have h1 : (v + d • sOne).1 = v.1 + d := by rw [Prod.fst_add, smul_sOne_fst]
  have h2 : (v + d • sOne).2 = v.2 := by rw [Prod.snd_add, smul_sOne_snd, add_zero]
  simp only [Task9.NS, h1, h2]

theorem NS_smul_sOne_sub (v : Spin) (d : ℝ) :
    NS (d • sOne - v) = (d - v.1) ^ 2 - sip v.2 v.2 := by
  have h1 : (d • sOne - v).1 = d - v.1 := by rw [Prod.fst_sub, smul_sOne_fst]
  have h2 : (d • sOne - v).2 = -v.2 := by
    rw [Prod.snd_sub, smul_sOne_snd, zero_sub]
  have h3 : sip (-v.2) (-v.2) = sip v.2 v.2 := by
    simp only [Task9.sip, Pi.neg_apply]; ring
  simp only [Task9.NS, h1, h2, h3]

/-- The symmetric diamond around `x` of intrinsic radius `d > 0` contains `x`. -/
theorem mem_symmetric_diamond (x : Spin) {d : ℝ} (hd : 0 < d) :
    x ∈ Task10.AlexandrovInterval (x - d • sOne) (x + d • sOne) := by
  have hmem : d • (sOne : Spin) ∈ IntFuture := smul_mem_intFuture one_mem_intFuture hd
  constructor
  · show x - (x - d • sOne) ∈ IntFuture
    simpa [sub_sub_cancel] using hmem
  · show (x + d • sOne) - x ∈ IntFuture
    simpa [add_sub_cancel_left] using hmem

/-- **§7 (central estimate).**  Every point of the symmetric diamond of intrinsic radius
`d` is at ambient distance `< 2d` from the centre. -/
theorem symmetric_diamond_subset_ball (x : Spin) {d : ℝ} (hd : 0 < d) :
    Task10.AlexandrovInterval (x - d • sOne) (x + d • sOne) ⊆ Metric.ball x (2 * d) := by
  rintro z ⟨h1, h2⟩
  set v : Spin := z - x with hv
  have e1 : z - (x - d • sOne) = v + d • sOne := by rw [hv]; abel
  have e2 : (x + d • sOne) - z = d • sOne - v := by rw [hv]; abel
  rw [Task10.CLt, e1, mem_intFuture_iff] at h1
  rw [Task10.CLt, e2, mem_intFuture_iff] at h2
  obtain ⟨hp1, hn1⟩ := h1
  obtain ⟨hp2, hn2⟩ := h2
  rw [NS_add_smul_sOne] at hn1
  rw [NS_smul_sOne_sub] at hn2
  have hfst1 : 0 < v.1 + d := by
    have : (v + d • sOne).1 = v.1 + d := by rw [Prod.fst_add, smul_sOne_fst]
    linarith [this ▸ hp1]
  have hfst2 : 0 < d - v.1 := by
    have : (d • sOne - v).1 = d - v.1 := by rw [Prod.fst_sub, smul_sOne_fst]
    linarith [this ▸ hp2]
  -- the two Lorentz-norm inequalities give the intrinsic bound on the spatial part
  have hsip : sip v.2 v.2 < d ^ 2 + v.1 ^ 2 := by nlinarith
  have hv1 : v.1 ^ 2 < d ^ 2 := by nlinarith
  have hE : Equad v < 3 * d ^ 2 := by
    simp only [Equad]; linarith
  have hnorm : ‖v‖ ^ 2 < (2 * d) ^ 2 := by
    have := norm_sq_le_Equad v
    nlinarith
  have : ‖v‖ < 2 * d := by
    have h2d : (0:ℝ) ≤ 2 * d := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 h2d hnorm
  rw [Metric.mem_ball, dist_eq_norm]
  exact this

/-- **§7 (central theorem).**  Arbitrarily small intrinsic chronological diamonds. -/
theorem exists_alexandrovInterval_subset_ball (x : Spin) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : Spin,
      x ∈ Task10.AlexandrovInterval p q ∧
      Task10.AlexandrovInterval p q ⊆ Metric.ball x ε := by
  set d : ℝ := ε / 2 with hd
  have hdpos : 0 < d := by positivity
  refine ⟨x - d • sOne, x + d • sOne, mem_symmetric_diamond x hdpos, ?_⟩
  have h := symmetric_diamond_subset_ball x hdpos
  have : (2 : ℝ) * d = ε := by rw [hd]; ring
  rwa [this] at h

/-! ## §8 Local basis -/

/-- **§8 (local basis).**  The intrinsic chronological diamonds form a local basis of the
pre-existing canonical topology of the carrier. -/
theorem exists_alexandrovInterval_subset_of_isOpen {U : Set Spin} (hU : IsOpen U) {x : Spin}
    (hx : x ∈ U) :
    ∃ p q : Spin,
      x ∈ Task10.AlexandrovInterval p q ∧ Task10.AlexandrovInterval p q ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨p, q, hmem, hsub⟩ := exists_alexandrovInterval_subset_ball x hε
  exact ⟨p, q, hmem, hsub.trans hball⟩

/-! ## §9a Reverse inclusion -/

/-- **§9 (reverse inclusion).**  Every canonically open set is open for the Alexandrov
topology.  In Lean's order this reads `alexandrovTopology ≤ canonical`, i.e. the Alexandrov
topology is (at least) as fine as the canonical one. -/
theorem isOpen_alexandrov_of_isOpen {U : Set Spin} (hU : IsOpen U) :
    IsOpen[alexandrovTopology] U := by
  have hcover : U = ⋃₀ {V : Set Spin | V ∈ alexandrovGenerators ∧ V ⊆ U} := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨p, q, hmem, hsub⟩ := exists_alexandrovInterval_subset_of_isOpen hU hx
      exact ⟨Task10.AlexandrovInterval p q, ⟨mem_alexandrovGenerators p q, hsub⟩, hmem⟩
    · rintro x ⟨V, ⟨-, hVU⟩, hxV⟩
      exact hVU hxV
  rw [hcover]
  exact TopologicalSpace.GenerateOpen.sUnion _
    (fun V hV => TopologicalSpace.GenerateOpen.basic V hV.1)

theorem alexandrovTopology_le_canonical :
    alexandrovTopology ≤ (inferInstance : TopologicalSpace Spin) := by
  intro U hU
  exact isOpen_alexandrov_of_isOpen hU

end Task24
