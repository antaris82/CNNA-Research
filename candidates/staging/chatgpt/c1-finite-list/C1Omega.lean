import Bridge.EdgeCStar.OmegaEdgeRealRank
import Bridge.EdgeCStar.OmegaEdgeRealOnto
import C1FiniteTests
import C1NativeGap

open LocalStar LocalStar.Rootless Energy
open scoped InnerProductSpace

namespace CNNAComparison

noncomputable section

variable (p : OmegaNode TreeN.zero)

local notation "V" => OmegaRealHilbert
local notation "A" => V →L[ℝ] V
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "ρ" => omegaRealEmbed p
local notation "F" => omegaRealSectorAlgebra p
local notation "eval" => omegaRealResponseEval p

theorem c1_response_mem (X : R181ResponseExpr) : eval X ∈ F := by
    induction X with
    | unit => exact (omegaRealSectorAlgebra p).one_mem
    | sector a => exact Algebra.subset_adjoin (Set.mem_range_self a)
    | sum _ _ hx hy => exact (omegaRealSectorAlgebra p).add_mem hx hy
    | scale r _ hx => exact (omegaRealSectorAlgebra p).smul_mem hx (realValue r)
    | product _ _ hx hy => exact (omegaRealSectorAlgebra p).mul_mem hx hy

theorem c1_expression_of_mem {T : A} (hT : T ∈ F) : ∃ X, eval X = T := by
    change T ∈ Algebra.adjoin ℝ (Set.range (omegaRealSector p)) at hT
    induction hT using Algebra.adjoin_induction with
    | mem g hg =>
        obtain ⟨a, rfl⟩ := hg
        exact ⟨.sector a, rfl⟩
    | algebraMap r =>
        refine ⟨.scale (realInput r) .unit, ?_⟩
        change realValue (realInput r) • (1 : A) = _
        rw [realInput_spec, Algebra.algebraMap_eq_smul_one]
    | add g k _ _ hg hk =>
        obtain ⟨X, rfl⟩ := hg
        obtain ⟨Y, rfl⟩ := hk
        exact ⟨.sum X Y, rfl⟩
    | mul g k _ _ hg hk =>
        obtain ⟨X, rfl⟩ := hg
        obtain ⟨Y, rfl⟩ := hk
        exact ⟨.product X Y, rfl⟩

theorem c1_expression_range : Set.range (eval) = (F : Set A) :=
    Set.ext (fun _ => ⟨fun ⟨X, hX⟩ => hX ▸ c1_response_mem p X,
        c1_expression_of_mem p⟩)

theorem c1_simultaneous (T : A) {m : ℕ} (x : Fin m → V) (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ F, ∀ i, ‖U (x i) - T (x i)‖ < ε := by
    apply FiniteTests.simultaneous (omegaRealSector p) (omega_real_sector_adjoint p) T _ x ε hε
    intro S h
    obtain ⟨r, rfl⟩ := omega_real_commutant_scalar p S h
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes r T

theorem c1_finite_list (T : A) (xs : List V) (ε : ℝ) (hε : 0 < ε) :
    ∃ X : R181ResponseExpr, ∀ x ∈ xs, ‖eval X x - T x‖ < ε := by
    obtain ⟨U, hU, hu⟩ := c1_simultaneous p T xs.get ε hε
    obtain ⟨X, rfl⟩ := c1_expression_of_mem p hU
    refine ⟨X, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact hu i

private theorem embed_neg (x : H) :
    ρ (omegaHaarCompletion_neg p x) = -ρ x := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, ← omega_real_embed_add, omegaHaarCompletion_add_neg_cancel, omega_real_embed_zero]

theorem c1_on_named (J : A) (hJ : ∀ x, ‖J x‖ = ‖x‖) (hsq : ∀ x, J (J x) = -x) :
    ∃ j : R165Endo p, (∀ x, ρ (j x) = J (ρ x)) ∧
        (∀ x y, omegaHaarCompletion_pair p (j x) (j y) = omegaHaarCompletion_pair p x y) ∧
        (∀ x, j (j x) = omegaHaarCompletion_neg p x) := by
    let j : H → H := fun x => omegaRealReconstruct p (J (ρ x))
    have hj (x : H) : ρ (j x) = J (ρ x) := omega_real_reconstruct_right p _
    have hi (x y : H) :
        omegaHaarCompletion_pair p (j x) (j y) = omegaHaarCompletion_pair p x y := by
        apply real_injective
        rw [omega_real_embed_pair, omega_real_embed_pair, hj, hj]
        exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) J).mp hJ _ _
    have h2 (x : H) : j (j x) = omegaHaarCompletion_neg p x := by
        apply omega_real_embed_injective p
        rw [hj, hj, hsq, embed_neg]
    exact ⟨j, hj, hi, h2⟩

theorem c1_named_list (J : A) (j : R165Endo p) (hj : ∀ x, ρ (j x) = J (ρ x))
    (xs : List H) (k : TreeN) :
    ∃ X : R181ResponseExpr, ∀ x ∈ xs, omegaHaarCompletion_energy p
        (omegaHaarCompletion_difference p (r181ResponseEval p X x) (j x)) ≤
            TreeR.ofQ (TOField.eps (K := QStar) k) := by
    obtain ⟨X, hX⟩ := c1_finite_list p J (xs.map (ρ)) _
        (Real.sqrt_pos.mpr (positive_precision k))
    refine ⟨X, ?_⟩
    intro x hx
    have hu := hX (ρ x) (List.mem_map_of_mem hx)
    rw [omega_real_response_intertwine, ← hj, ← omega_real_embed_difference] at hu
    have he := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hu
    rw [omega_real_embed_energy, Real.sq_sqrt (positive_precision k).le] at he
    apply (real_le _ _).mpr
    rw [real_ofQ]
    exact he.le

theorem c1_bad_unit (J : A) (hJ : ∀ x, ‖J x‖ = ‖x‖) (hsq : ∀ x, J (J x) = -x)
    {T : A} (hT : T ∈ F) : ∃ x : V, ‖x‖ = 1 ∧ 1 ≤ ‖T x - J x‖ := by
    obtain ⟨X, rfl⟩ := c1_expression_of_mem p hT
    obtain ⟨j, hj, hi, h2⟩ := c1_on_named p J hJ hsq
    obtain ⟨x, hx, he⟩ := c1_native_distance_witness p j hi h2 X
    refine ⟨ρ x, ?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [omega_real_embed_energy, ← omegaHaarCompletion_pair_self, hx, real_one, one_pow]
    · apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
      rw [one_pow, omega_real_response_intertwine, ← hj, ← omega_real_embed_difference,
          omega_real_embed_energy, ← real_one]
      exact (real_le _ _).mp he

theorem c1_witness_outside_list (J : A) (hJ : ∀ x, ‖J x‖ = ‖x‖)
    (hsq : ∀ x, J (J x) = -x) (xs : List V) (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ X : R181ResponseExpr, (∀ x ∈ xs, ‖eval X x - J x‖ < ε) ∧
        ∃ y : V, y ∉ xs ∧ ‖y‖ = 1 ∧ 1 ≤ ‖eval X y - J y‖ := by
    obtain ⟨X, hx⟩ := c1_finite_list p J xs ε hε
    obtain ⟨y, hy, he⟩ := c1_bad_unit p J hJ hsq (c1_response_mem p X)
    exact ⟨X, hx, y, fun h => (not_lt_of_ge he) ((hx y h).trans_le h1), hy, he⟩

theorem c1_operator_gap (J : A) (hJ : ∀ x, ‖J x‖ = ‖x‖) (hsq : ∀ x, J (J x) = -x)
    {T : A} (hT : T ∈ F) : 1 ≤ ‖T - J‖ := by
    obtain ⟨x, hx, he⟩ := c1_bad_unit p J hJ hsq hT
    have hu := (T - J).le_opNorm x
    rw [hx, mul_one, sub_apply] at hu
    exact he.trans hu

theorem c1_zero_attains (J : A) (hJ : ∀ x, ‖J x‖ = ‖x‖) (hsq : ∀ x, J (J x) = -x) :
    (0 : A) ∈ F ∧ ‖(0 : A) - J‖ = 1 := by
    have hz := (omegaRealSectorAlgebra p).zero_mem
    refine ⟨hz, le_antisymm ?_ (c1_operator_gap p J hJ hsq hz)⟩
    rw [zero_sub, norm_neg]
    exact J.opNorm_le_bound zero_le_one (fun x => by rw [hJ, one_mul])

theorem c1_distance_one (J : A) (hJ : ∀ x, ‖J x‖ = ‖x‖) (hsq : ∀ x, J (J x) = -x) :
    Metric.infDist J (F : Set A) = 1 := by
    apply le_antisymm
    · obtain ⟨hz, he⟩ := c1_zero_attains p J hJ hsq
      have h := Metric.infDist_le_dist_of_mem (x := J) (s := (F : Set A)) hz
      rw [dist_comm, dist_eq_norm, he] at h
      exact h
    · apply (Metric.le_infDist ⟨0, (omegaRealSectorAlgebra p).zero_mem⟩).mpr
      intro T hT
      rw [dist_comm, dist_eq_norm]
      exact c1_operator_gap p J hJ hsq hT

theorem c1_finite_tests_exact_distance (J : A)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) (hsq : ∀ x, J (J x) = -x) :
    (∀ (xs : List V) (ε : ℝ), 0 < ε →
        ∃ X : R181ResponseExpr, ∀ x ∈ xs, ‖eval X x - J x‖ < ε) ∧
    (∀ T ∈ F, ∃ x : V, ‖x‖ = 1 ∧ 1 ≤ ‖T x - J x‖) ∧
    Metric.infDist J (F : Set A) = 1 ∧ Metric.infDist J (closure (F : Set A)) = 1 := by
    have hd := c1_distance_one p J hJ hsq
    exact ⟨c1_finite_list p J, fun _ => c1_bad_unit p J hJ hsq,
        hd, Metric.infDist_closure.trans hd⟩

end

end CNNAComparison
