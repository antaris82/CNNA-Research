import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveStrongTopology.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveStrongTopology.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dist_inverse_probe_eq (f g : E ≃ₗᵢ[ℝ] E) (x : E) :
    dist (f.symm x) (g.symm x) = dist (f (g.symm x)) x := by
    rw [← f.isometry.dist_eq (f.symm x) (g.symm x), f.apply_symm_apply, dist_comm]

theorem inverse_finite_probes_from_forward
    (f g : E ≃ₗᵢ[ℝ] E) (test : Finset E) (ε : ℝ)
    (h : ∀ x ∈ test, dist (f (g.symm x)) (g (g.symm x)) < ε) :
    ∀ x ∈ test, dist (f.symm x) (g.symm x) < ε := by
    intro x hx
    rw [dist_inverse_probe_eq]
    simpa only [g.apply_symm_apply] using h x hx

omit [NormedSpace ℝ E] in
theorem two_isometries_finite_probe_bound (f g : E → E) (hf : Isometry f) (hg : Isometry g)
    (x y : E) : dist (f x) (g x) ≤ 2 * dist x y + dist (f y) (g y) := by
    calc
    _ ≤ dist (f x) (f y) + dist (f y) (g y) + dist (g y) (g x) :=
        dist_triangle4 _ _ _ _
    _ = _ := by
        rw [hf.dist_eq, hg.dist_eq, dist_comm y x]
        ring

omit [NormedSpace ℝ E] in
theorem dense_probe_extension {F : Set E} (hF : Dense F) (f g : E → E)
    (hf : Isometry f) (hg : Isometry g) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ F, dist (f y) (g y) < ε/3 → dist (f x) (g x) < ε := by
    have hh := Metric.mem_closure_iff.mp (hF x) (ε/3) (by linarith)
    obtain ⟨y, hy, hxy⟩ := hh
    refine ⟨y, hy, fun h => ?_⟩
    linarith [two_isometries_finite_probe_bound f g hf hg x y]

open Filter Topology

noncomputable def strong_isometry_limit {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → E ≃ₗᵢ[ℝ] E) (g : E → E)
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : E →ₗᵢ[ℝ] E where
    toFun := g
    map_add' x y := by
        apply tendsto_nhds_unique (h (x + y))
        simpa only [map_add] using (h x).add (h y)
    map_smul' c x := by
        apply tendsto_nhds_unique (h (c • x))
        simpa only [map_smul, RingHom.id_apply] using (h x).const_smul c
    norm_map' x := by
        apply tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp (h x))
        simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using
            (tendsto_const_nhds : Tendsto (fun _ : ι => ‖x‖) l (𝓝 ‖x‖))

theorem inverse_limits_compose {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → E ≃ₗᵢ[ℝ] E) (g k : E → E)
    (hg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hk : ∀ x, Tendsto (fun i => (f i).symm x) l (𝓝 (k x))) :
    ∀ x, g (k x) = x := by
    intro x
    have hh := hg (k x)
    have hd : Tendsto (fun i => dist (f i (k x)) x) l (𝓝 (dist (g (k x)) x)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hh
    have he : Tendsto (fun i => dist (f i (k x)) x) l (𝓝 0) := by
        have hc : Continuous (fun y : E => dist (k x) y) := continuous_const.dist continuous_id
        have hdist := hc.continuousAt.tendsto.comp (hk x)
        have eqfun : (fun i => dist (f i (k x)) x) = (fun i => dist (k x) ((f i).symm x)) := by
            funext i
            rw [← (f i).isometry.dist_eq (k x) ((f i).symm x), (f i).apply_symm_apply]
        rw [eqfun]
        simpa only [dist_self, Function.comp_def] using hdist
    exact dist_eq_zero.mp (tendsto_nhds_unique hd he)

theorem strongStar_limits_are_inverse {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → E ≃ₗᵢ[ℝ] E) (g k : E → E)
    (hg : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hk : ∀ x, Tendsto (fun i => (f i).symm x) l (𝓝 (k x))) :
    Function.LeftInverse k g ∧ Function.RightInverse k g := by
    refine ⟨?_, inverse_limits_compose l f g k hg hk⟩
    exact inverse_limits_compose l (fun i => (f i).symm) k g hk hg

end CNNAComparison.PrimitiveClosure
