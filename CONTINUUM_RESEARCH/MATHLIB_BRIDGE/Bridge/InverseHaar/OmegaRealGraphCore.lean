import Bridge.InverseHaar.OmegaRealIntertwining
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealGraphCore.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealGraphCore.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless LocalStar.Energy

noncomputable section

def p96CoreGraphSpan (b : TreeN) : Submodule ℝ (p96H b × p96H b) :=
  Submodule.span ℝ (Set.range (fun p : p96Core b =>
    (p96RealMeanFreeEmbed _ p,p96RealMeanFreeEmbed _ (p96CoreEnergy b p))))

private theorem p96_embedded_span_dense (b : TreeN) (y : p96H b) :
    y ∈ (Submodule.span ℝ (Set.range (p96RealMeanFreeEmbed (p96Q b)))).topologicalClosure := by
  apply closure_subtype.mpr
  let S := Submodule.span ℝ (Set.range (p96RealMeanFreeEmbed (p96Q b)))
  change y.val ∈ closure (Subtype.val '' (S : Set (p96H b)))
  have he : Subtype.val '' (S : Set (p96H b)) = (S.map (p96H b).subtype : Set (Coeff (p96Word b))) := rfl
  rw [he,Submodule.map_span,← Set.range_comp]
  exact y.property

theorem p96_graph_core (b : TreeN) :
    ↑(p96CoreGraphSpan b).topologicalClosure =
      {z : p96H b × p96H b | p96EnergyGraph b z.1 z.2} := by
  let A := p96CoreGraphSpan b
  let F : p96H b →L[ℝ] (p96H b × p96H b) := (p96Inverse b).prod (ContinuousLinearMap.id ℝ _)
  let L : (p96H b × p96H b) →L[ℝ] p96H b :=
    (p96Inverse b).comp (ContinuousLinearMap.snd ℝ _ _) - ContinuousLinearMap.fst ℝ _ _
  have hL (z : p96H b × p96H b) : z ∈ L.ker ↔ p96EnergyGraph b z.1 z.2 :=
    sub_eq_zero.trans (p96_energy_graph_iff_inverse b z.1 z.2).symm
  apply Set.Subset.antisymm
  · have hs : A ≤ L.ker := by
      apply Submodule.span_le.2
      rintro _ ⟨p,rfl⟩
      exact (hL _).2 (p96_energy_graph_native b p)
    intro z hz
    exact (hL z).1 (A.topologicalClosure_minimal hs L.isClosed_ker hz)
  · intro z hz
    have hF : F z.2 = z := Prod.ext ((p96_energy_graph_iff_inverse b _ _).1 hz) rfl
    rw [← hF]
    apply map_mem_closure F.continuous (p96_embedded_span_dense b z.2)
    intro y hy
    change y ∈ Submodule.span ℝ (Set.range (p96RealMeanFreeEmbed (p96Q b))) at hy
    have hs : Submodule.span ℝ (Set.range (p96RealMeanFreeEmbed (p96Q b))) ≤ A.comap F.toLinearMap := by
      apply Submodule.span_le.2
      rintro _ ⟨p,rfl⟩
      change (p96Inverse b (p96RealMeanFreeEmbed _ p),p96RealMeanFreeEmbed _ p) ∈ A
      let r := p96CoreInverse b p
      have hr : p96RealMeanFreeEmbed _ (p96CoreEnergy b r) = p96RealMeanFreeEmbed _ p := by
        apply Subtype.ext
        apply (p96_real_embed_eq_iff _ (TOField.natCast_pos (TreeN.zero_lt_succ _)) _ _).2
        exact (p3co_spectral_inverse_right _ (TreeN.zero_lt_succ _) p.val p.property.2)
      rw [p96_inverse_native,← hr]
      exact Submodule.subset_span (Set.mem_range_self r)
    exact hs hy

end

end CNNAComparison.InverseHaar
