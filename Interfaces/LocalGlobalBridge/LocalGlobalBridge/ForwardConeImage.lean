import Rootless_Global.G0pFiniteForwardReach
import LocalGlobalBridge.FiniteImageScope

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- The independently constructed primitive forward cone is *exactly*
the image of the explicit word map. This is an image characterization,
not a surjection onto the full homogeneous Ω-tree or the whole slice. -/
theorem finiteForwardReach_iff_wordImage (axis : Child b)
    (v : OmegaNode axis.idx) :
    FiniteForwardReach axis v ↔
      ∃ w : Word (Child b), wordToOmega axis w = v := by
  constructor
  · intro hv
    induction hv with
    | origin =>
        exact ⟨[], rfl⟩
    | next v hv c ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨c :: w, ?_⟩
        rw [wordToOmega_cons, hw]
  · rintro ⟨w, rfl⟩
    induction w with
    | nil =>
        exact FiniteForwardReach.origin
    | cons c w ih =>
        rw [wordToOmega_cons]
        exact FiniteForwardReach.next (wordToOmega axis w) ih c

/-- Every cone vertex has a unique word address. No classical choice or
unproved global inverse map is introduced. -/
theorem finiteForwardReach_unique_word (axis : Child b)
    (v : OmegaNode axis.idx) (hv : FiniteForwardReach axis v) :
    ∃ w : Word (Child b),
      wordToOmega axis w = v ∧
      ∀ t : Word (Child b), wordToOmega axis t = v → t = w := by
  obtain ⟨w, hw⟩ := (finiteForwardReach_iff_wordImage axis v).mp hv
  refine ⟨w, hw, ?_⟩
  intro t ht
  exact wordToOmega_injective axis (ht.trans hw.symm)

/-- Every ambient edge between two vertices of this cone has local word
representatives that themselves form a primitive directed word edge. -/
theorem finiteForwardReach_reflect_ambient_edge (axis : Child b)
    (v w : OmegaNode axis.idx)
    (hv : FiniteForwardReach axis v)
    (hw : FiniteForwardReach axis w)
    (he : omegaEdge axis v w) :
    ∃ p q : Word (Child b),
      wordToOmega axis p = v ∧ wordToOmega axis q = w ∧
      wordEdge p q := by
  obtain ⟨p, hp⟩ := (finiteForwardReach_iff_wordImage axis v).mp hv
  obtain ⟨q, hq⟩ := (finiteForwardReach_iff_wordImage axis w).mp hw
  refine ⟨p, q, hp, hq, ?_⟩
  apply (wordOmega_edge_iff axis p q).mpr
  rw [hp, hq]
  exact he

end LocalGlobalBridge
