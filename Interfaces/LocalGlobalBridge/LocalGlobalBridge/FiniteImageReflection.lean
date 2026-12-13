import LocalGlobalBridge.GlueChainImageTransport

namespace LocalGlobalBridge

variable {b : TreeN}

/-- Exact reflection of finite vertex membership from the embedded image.
 This uses only injectivity of the explicitly constructed word map. -/
theorem finiteTreeVertexImage_word_iff (axis : Child b)
    (T : LocalStar.FTree b) (p : Word (Child b)) :
    finiteTreeVertexImage axis T (wordToOmega axis p) ↔
      ListOps.InL p T.verts := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := h
    have hp : w = p := wordToOmega_injective axis he
    rw [hp] at hw
    exact hw
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- Exact reflection of primitive edge membership from the embedded image.
 In this word model a primitive directed edge is determined by its child. -/
theorem finiteTreeEdgeImage_word_iff (axis : Child b)
    (T : LocalStar.FTree b) (e : Word.Edge (Child b)) :
    finiteTreeEdgeImage axis T
        (wordToOmega axis e.parent) (wordToOmega axis e.child) ↔
      ListOps.InL e T.edges := by
  constructor
  · intro h
    obtain ⟨f, hf, _, hc⟩ := h
    have hchild : f.child = e.child := wordToOmega_injective axis hc
    have heq : f = e := Word.Edge.eq_of_child hchild
    rw [heq] at hf
    exact hf
  · intro he
    exact ⟨e, he, rfl, rfl⟩

/-- A primitive edge in the finite image has one uniquely recoverable
 local edge witness. No inverse on all ambient Ω vertices is asserted. -/
theorem finiteTreeEdgeImage_unique_preimage (axis : Child b)
    (T : LocalStar.FTree b)
    (v w : LocalStar.Rootless.OmegaNode axis.idx)
    (h : finiteTreeEdgeImage axis T v w) :
    ∃ e : Word.Edge (Child b),
      (ListOps.InL e T.edges ∧
       wordToOmega axis e.parent = v ∧ wordToOmega axis e.child = w) ∧
      ∀ f : Word.Edge (Child b),
        wordToOmega axis f.child = w → f = e := by
  obtain ⟨e, he, hv, hw⟩ := h
  refine ⟨e, ⟨he, hv, hw⟩, ?_⟩
  intro f hf
  have hc : f.child = e.child :=
    wordToOmega_injective axis (hf.trans hw.symm)
  exact Word.Edge.eq_of_child hc

end LocalGlobalBridge
