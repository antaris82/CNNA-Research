import Bridge.StrongClosure.NativeOrbitWedgeControl
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate NativeOrbitWedgeDense.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.NativeOrbitWedgeDense.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless InnerProductSpace NormedSpace

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]

omit [CompleteSpace E] [Nontrivial E] in
theorem expControlled_close_swap {M : Submonoid (E →L[ℝ] E)} {x y : E}
    (h : ExpControlled M (planeWedge x y)) : ExpControlled M (planeWedge y x) := by
    rw [wedge_skew_swap x y, ← neg_one_smul ℝ (planeWedge x y)]
    exact expControlled_smul h (-1)

noncomputable def controlledRightSpace (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) (x : E) : Submodule ℝ E where
    carrier := {y | ExpControlled M (planeWedge x y)}
    zero_mem' := by
        change ExpControlled M (planeWedge x 0)
        rw [← zero_smul ℝ x, planeWedge_smul_right, zero_smul]
        intro t
        rw [smul_zero, exp_zero]
        exact M.one_mem
    add_mem' {y z} hy hz := by
        change ExpControlled M (planeWedge x (y + z))
        rw [wedge_add_right]
        exact expControlled_add M hM (planeWedge_skew _ _) (planeWedge_skew _ _) hy hz
    smul_mem' r y hy := by
        change ExpControlled M (planeWedge x (r • y))
        rw [planeWedge_smul_right]
        exact expControlled_smul hy r

omit [Nontrivial E] in
theorem planeWedge_continuous_right (x : E) : Continuous (planeWedge x) := by
    have hc : Continuous (fun y : E => rankOne ℝ y x) := by
        change Continuous (fun y : E => (ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ x)) y)
        exact (ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ x)).continuous
    have hd : Continuous (fun y : E => rankOne ℝ x y) := by
        have h := hc.star
        simpa only [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne] using h
    exact hc.sub hd

theorem controlledRightSpace_closed (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) (x : E) :
    IsClosed (controlledRightSpace M hM x : Set E) := by
    have h : (controlledRightSpace M hM x : Set E) =
        ⋂ t : ℝ, (fun y => exp (t • planeWedge x y)) ⁻¹' (M : Set (E →L[ℝ] E)) := by
        ext y
        change ExpControlled M (planeWedge x y) ↔ _
        simp only [Set.mem_iInter, Set.mem_preimage, ExpControlled]
        rfl
    rw [h]
    apply isClosed_iInter
    intro t
    apply hM.preimage
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    exact exp_continuous.comp ((continuous_const : Continuous (fun _ : E => t)).smul (planeWedge_continuous_right x))

theorem all_wedges_of_native_orbit_total {o : N} (ρ : CompatibleWords E o)
    (hd : DenseRange ρ.embed) (ht : primitiveClosedSpan ρ = ⊤) (x y : E) :
    ExpControlled (primitiveControlClosure ρ) (planeWedge x y) := by
    let M := primitiveControlClosure ρ
    have hM : IsClosed (M : Set (E →L[ℝ] E)) := primitiveControlClosure_closed ρ
    have extend (v : E) (hv : ∀ a ∈ primitiveOrbit ρ, ExpControlled M (planeWedge v a)) (x : E) :
        ExpControlled M (planeWedge v x) := by
        have hS : Submodule.span ℝ (primitiveOrbit ρ) ≤ controlledRightSpace M hM v :=
            Submodule.span_le.mpr hv
        have hc : primitiveClosedSpan ρ ≤ controlledRightSpace M hM v :=
            Submodule.topologicalClosure_minimal _ hS (controlledRightSpace_closed M hM v)
        apply hc
        rw [ht]
        exact Submodule.mem_top
    have horbit (a : E) (ha : a ∈ primitiveOrbit ρ) (b : E) (hb : b ∈ primitiveOrbit ρ) :
        ExpControlled M (planeWedge a b) := by
        obtain ⟨w,rfl⟩ := ha
        obtain ⟨v,rfl⟩ := hb
        exact all_native_orbit_wedges ρ hd w v
    exact extend x (fun a ha => expControlled_close_swap (extend a (horbit a ha) x)) y

end CNNAComparison.PrimitiveClosure
