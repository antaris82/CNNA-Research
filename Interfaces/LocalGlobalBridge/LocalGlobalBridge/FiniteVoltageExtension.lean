import LocalGlobalBridge.WordConePrimitiveEnergy
import Rootless_Global.G0sFiniteDirichletScope

open ListOps

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- An injective word embedding preserves equality point indicators.
This depends on actual Ω-node decidable equality, not classical choice. -/
theorem wordToOmega_pt (axis : Child b)
    (a x : Word (Child b)) :
    LocalStar.pt (wordToOmega axis a) (wordToOmega axis x) =
      LocalStar.pt a x := by
  by_cases h : x = a
  · subst x
    rw [LocalStar.pt_self, LocalStar.pt_self]
  · have hi : wordToOmega axis x ≠ wordToOmega axis a := by
      intro he
      exact h (wordToOmega_injective axis he)
    rw [LocalStar.pt_ne hi, LocalStar.pt_ne h]

/-- A constructive extension of a finite word-potential to the entire Ω
carrier, by finite point interpolation. Values outside the selected tree
are chosen as zero; no canonical global harmonic extension is implied. -/
def omegaFiniteVoltageExtension (axis : Child b)
    (T : LocalStar.FTree b) (u : Word (Child b) → QStar) :
    OmegaNode axis.idx → QStar :=
  fun v => LocalStar.sumL T.verts
    (fun w => LocalStar.pt (wordToOmega axis w) v * u w)

/-- Restricting the explicit Ω extension to the finite tree recovers
*every* prescribed local potential. This is the required surjectivity of
finite restrictions, derived instead of assumed. -/
theorem omegaFiniteVoltageExtension_at_word (axis : Child b)
    (T : LocalStar.FTree b) (u : Word (Child b) → QStar)
    (x : Word (Child b)) (hx : InL x T.verts) :
    omegaFiniteVoltageExtension axis T u (wordToOmega axis x) = u x := by
  change LocalStar.sumL T.verts
      (fun w => LocalStar.pt (wordToOmega axis w)
        (wordToOmega axis x) * u w) = u x
  calc
    LocalStar.sumL T.verts
        (fun w => LocalStar.pt (wordToOmega axis w)
          (wordToOmega axis x) * u w) =
      LocalStar.sumL T.verts (fun w => LocalStar.pt x w * u w) := by
        apply LocalStar.sumL_congr
        intro w _
        rw [wordToOmega_pt axis w x, LocalStar.pt_comm w x]
    _ = u x := LocalStar.sumL_pt_mem T.nodup hx u

/-- The global carrier admits an explicit extension of any finite-tree
potential. This does not say that arbitrary local *infinite* fields extend
with finite global energy. -/
theorem exists_omegaFiniteVoltageExtension (axis : Child b)
    (T : LocalStar.FTree b) (u : Word (Child b) → QStar) :
    ∃ U : OmegaNode axis.idx → QStar,
      ∀ x : Word (Child b), InL x T.verts →
        U (wordToOmega axis x) = u x := by
  exact ⟨omegaFiniteVoltageExtension axis T u,
    omegaFiniteVoltageExtension_at_word axis T u⟩

/-- The constructed extension preserves the energy on the selected
primitive edge set exactly; not on every edge in the infinite Ω graph. -/
theorem omegaFiniteVoltageExtension_energy (axis : Child b)
    (T : LocalStar.FTree b) (u : Word (Child b) → QStar) :
    omegaEnergyOn axis.idx (omegaFiniteVoltageExtension axis T u)
        (omegaFiniteTreeEdges axis T) = LocalStar.FTree.energyT T u := by
  rw [finiteTree_energy_eq_omega axis T (omegaFiniteVoltageExtension axis T u)]
  exact LocalStar.FTree.energyT_congr_fun T
    (omegaFiniteVoltageExtension_at_word axis T u)

end LocalGlobalBridge
