import Bridge.AveragedChannel.Closure
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Limit.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Limit.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped BigOperators Topology
namespace CNNA.CL89
section Limit

variable {A : Type*} [NormedRing A] [NormOneClass A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℝ A] [StarModule ℝ A]
variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] [SMulCommClass ℝ 𝕜 A]
variable {q : ℕ} (S : Fin q → A)

theorem wordSpan_exists_scalar_limit [Algebra ℝ 𝕜] (hq : 2 ≤ q) (hS : ChildRelations S)
    (hin : ∀ t : ℝ, (t • (1 : A)) = (algebraMap ℝ 𝕜 t) • (1 : A))
    {X : A} (hX : X ∈ wordSpan (𝕜 := 𝕜) S) :
    ∃ c : 𝕜, Tendsto (fun n => (transfer S)^[n] X) atTop (𝓝 (c • (1 : A))) := by
  refine Submodule.span_induction (p := fun y _ =>
    ∃ c : 𝕜, Tendsto (fun n => (transfer S)^[n] y) atTop (𝓝 (c • (1 : A)))) ?_ ?_ ?_ ?_ hX
  · intro y hy
    obtain ⟨⟨u,v⟩, rfl⟩ := hy
    refine ⟨algebraMap ℝ 𝕜 (moment (q := q) u v), ?_⟩
    rw [← hin]
    exact tendsto_monomial S hq hS u v
  · refine ⟨0, ?_⟩
    simp only [zero_smul, Function.iterate_fixed (transfer_zero S)]
    exact tendsto_const_nhds
  · intro x y _ _ hx hy
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b, ?_⟩
    simp only [add_smul, transfer_iter_add]
    exact ha.add hb
  · intro t x _ hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨t*a, ?_⟩
    simp only [mul_smul, transfer_iter_scalar]
    exact ha.const_smul t

omit [StarModule ℝ A] in
theorem limit_dist_le (hq : 2 ≤ q) (hS : ChildRelations S)
    {X Y LX LY : A} (hx : Tendsto (fun n => (transfer S)^[n] X) atTop (𝓝 LX))
    (hy : Tendsto (fun n => (transfer S)^[n] Y) atTop (𝓝 LY)) : dist LX LY ≤ dist X Y := by
  apply le_of_tendsto (hx.dist hy)
  refine Eventually.of_forall fun n => ?_
  simp only [dist_eq_norm, ← transfer_iter_sub]
  exact norm_transfer_iter_le S (by omega) hS n _

theorem closure_exists_scalar_limit [Algebra ℝ 𝕜] [CompleteSpace A] [CompleteSpace 𝕜]
    (hq : 2 ≤ q) (hS : ChildRelations S)
    (hin : ∀ t : ℝ, (t • (1 : A)) = (algebraMap ℝ 𝕜 t) • (1 : A))
    {X : A} (hX : X ∈ closure (wordSpan (𝕜 := 𝕜) S : Set A)) :
    ∃ c : 𝕜, Tendsto (fun n => (transfer S)^[n] X) atTop (𝓝 (c • (1 : A))) := by
  have hc : CauchySeq (fun n => (transfer S)^[n] X) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨Y,hY,hd⟩ := Metric.mem_closure_iff.mp hX (ε/3) (by linarith)
    obtain ⟨c,hy⟩ := wordSpan_exists_scalar_limit S hq hS hin hY
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε/3) (by linarith)
    refine ⟨N, fun n hn m hm => ?_⟩
    have hc' (k : ℕ) : dist ((transfer S)^[k] X) ((transfer S)^[k] Y) ≤ dist X Y := by
      simp only [dist_eq_norm, ← transfer_iter_sub]
      exact norm_transfer_iter_le S (by omega) hS k _
    have h₁ := dist_triangle ((transfer S)^[n] X) ((transfer S)^[n] Y) ((transfer S)^[m] X)
    have h₂ := dist_triangle ((transfer S)^[n] Y) ((transfer S)^[m] Y) ((transfer S)^[m] X)
    have h₃ := hN n hn m hm
    have h₄ := hc' n
    have h₅ := hc' m
    rw [dist_comm ((transfer S)^[m] Y) ((transfer S)^[m] X)] at h₂
    linarith
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  have hiso : Isometry (fun c : 𝕜 => c • (1 : A)) := by
    apply Isometry.of_dist_eq
    intro c d
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, norm_one, mul_one]
  have hclosed : IsClosed (Set.range (fun c : 𝕜 => c • (1 : A))) :=
    hiso.isClosedEmbedding.isClosed_range
  have hL' : L ∈ closure (Set.range (fun c : 𝕜 => c • (1 : A))) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨Y,hY,hd⟩ := Metric.mem_closure_iff.mp hX ε hε
    obtain ⟨c,hy⟩ := wordSpan_exists_scalar_limit S hq hS hin hY
    exact ⟨c • (1 : A), ⟨c,rfl⟩, (limit_dist_le S hq hS hL hy).trans_lt hd⟩
  rw [hclosed.closure_eq] at hL'
  obtain ⟨c,rfl⟩ := hL'
  exact ⟨c,hL⟩

end Limit
end CNNA.CL89
