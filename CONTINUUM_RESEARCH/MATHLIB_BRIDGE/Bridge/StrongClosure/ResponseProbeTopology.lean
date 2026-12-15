import Bridge.StrongClosure.PrimitiveStrongTopology
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate ResponseProbeTopology.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.ResponseProbeTopology.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open Filter Topology

namespace CNNAComparison.PrimitiveClosure

theorem finite_common_probe_radius {I X : Type*} [PseudoMetricSpace X]
    (g : I → X) (U : I → Set X) (hU : ∀ i, U i ∈ 𝓝 (g i)) (s : Finset I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, Metric.ball (g i) ε ⊆ U i := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a, ha, hsa⟩ := ih
      obtain ⟨b, hb, hib⟩ := Metric.mem_nhds_iff.mp (hU i)
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (Metric.ball_subset_ball (min_le_right _ _)).trans hib
      · exact (Metric.ball_subset_ball (min_le_left _ _)).trans (hsa j hj)

theorem mem_closure_of_finite_probes {I X W : Type*} [PseudoMetricSpace X]
    (f : W → I → X) (g : I → X)
    (h : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
        ∃ w, ∀ i ∈ s, dist (f w i) (g i) < ε) : g ∈ closure (Set.range f) := by
    apply mem_closure_iff_nhds'.mpr
    intro N hN
    rw [nhds_pi] at hN
    obtain ⟨I, U, hU, hsub⟩ := Filter.mem_pi'.mp hN
    obtain ⟨ε,hε,hB⟩ := finite_common_probe_radius g U hU I
    obtain ⟨w, hw⟩ := h I ε hε
    refine ⟨⟨f w, ⟨w,rfl⟩⟩, hsub ?_⟩
    exact fun i hi => hB i hi (hw i hi)

theorem finite_probes_of_mem_closure {I X W : Type*} [PseudoMetricSpace X]
    (f : W → I → X) (g : I → X) (h : g ∈ closure (Set.range f))
    (s : Finset I) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, ∀ i ∈ s, dist (f w i) (g i) < ε := by
    have hu : Set.pi (↑s : Set I) (fun i => Metric.ball (g i) ε) ∈ 𝓝 g := by
        rw [nhds_pi]
        exact Filter.pi_mem_pi s.finite_toSet (fun i _ => Metric.ball_mem_nhds _ hε)
    obtain ⟨r, hr⟩ := mem_closure_iff_nhds'.mp h _ hu
    obtain ⟨w, hw⟩ := r.2
    exact ⟨w, fun i hi => by rw [hw]; exact hr i hi⟩

theorem closure_range_comap_neBot {I X W : Type*} [TopologicalSpace X]
    (f : W → I → X) (g : I → X) (h : g ∈ closure (Set.range f)) :
    NeBot (Filter.comap f (𝓝 g)) := by
    refine Filter.comap_neBot (fun s hs => ?_)
    obtain ⟨v,hv⟩ := mem_closure_iff_nhds'.mp h _ hs
    obtain ⟨w,hw⟩ := v.2
    exact ⟨w, hw ▸ hv⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strong_closure_range_upper {W : Type*} (F : W → E ≃ₗᵢ[ℝ] E)
    {g : E → E} (h : g ∈ closure (Set.range (fun w => (F w : E → E)))) :
    g ∈ Set.range (fun T : E →ₗᵢ[ℝ] E => (T : E → E)) := by
    let f : W → E → E := fun w => F w
    let l := Filter.comap f (𝓝 g)
    have : l.NeBot := closure_range_comap_neBot f g h
    have H : Tendsto f l (𝓝 g) := Filter.map_comap_le
    have hpt (x : E) : Tendsto (fun i => F i x) l (𝓝 (g x)) :=
        (continuous_apply x).continuousAt.tendsto.comp H
    exact ⟨strong_isometry_limit l F g hpt,rfl⟩

def strongStarAction (T : E ≃ₗᵢ[ℝ] E) : E ⊕ E → E :=
    Sum.elim T T.symm

theorem strongStar_closure_range_upper {W : Type*} (F : W → E ≃ₗᵢ[ℝ] E)
    {g : E ⊕ E → E} (h : g ∈ closure (Set.range (fun w => strongStarAction (F w)))) :
    g ∈ Set.range (fun T : E ≃ₗᵢ[ℝ] E => strongStarAction T) := by
    let f : W → E ⊕ E → E := fun w => strongStarAction (F w)
    let l := Filter.comap f (𝓝 g)
    have : l.NeBot := closure_range_comap_neBot f g h
    have H : Tendsto f l (𝓝 g) := Filter.map_comap_le
    let L : E → E := fun x => g (.inl x)
    let K : E → E := fun x => g (.inr x)
    have hl (x : E) : Tendsto (fun i => F i x) l (𝓝 (L x)) :=
        (continuous_apply (Sum.inl x : E ⊕ E)).continuousAt.tendsto.comp H
    have hk (x : E) : Tendsto (fun i => (F i).symm x) l (𝓝 (K x)) :=
        (continuous_apply (Sum.inr x : E ⊕ E)).continuousAt.tendsto.comp H
    have inv := strongStar_limits_are_inverse l F L K hl hk
    let t := strong_isometry_limit l F L hl
    let U := LinearIsometryEquiv.ofSurjective t inv.2.surjective
    have hf (x : E) : U x = L x := rfl
    have hi (x : E) : U.symm x = K x := by
        apply U.injective
        rw [U.apply_symm_apply, hf, inv.2 x]
    refine ⟨U, ?_⟩
    funext x
    cases x with
    | inl x => exact hf x
    | inr x => exact hi x

end CNNAComparison.PrimitiveClosure
