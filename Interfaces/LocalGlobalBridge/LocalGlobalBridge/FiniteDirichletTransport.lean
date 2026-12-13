import LocalGlobalBridge.FiniteVoltageExtension
import LocalStar.GlueChainDirichletInvariance

open ListOps

namespace LocalGlobalBridge

open LocalStar.Rootless

variable {b : TreeN}

/-- Actual image of a finite local terminal carrier, without asserting
that it is a boundary of the entire homogeneous Ω-tree. -/
def finiteOmegaTerminalImage (axis : Child b) (T : LocalStar.FTree b)
    (B : Word (Child b) → Bool) (v : OmegaNode axis.idx) : Prop :=
  ∃ x : Word (Child b), InL x T.verts ∧ B x = true ∧
    wordToOmega axis x = v

/-- The explicitly constructed harmonic finite Ω voltage minimizes
unit-edge energy against *every Ω competitor* with the same finite
terminal data. Surjectivity of finite restrictions is proved separately. -/
theorem finiteOmega_harmonic_minimizes (axis : Child b)
    (T : LocalStar.FTree b) (B : Word (Child b) → Bool)
    (hB : LocalStar.FTree.BNonempty T B)
    (f : Word (Child b) → QStar) :
    omegaFiniteDirichletLeast axis.idx
      (omegaFiniteTreeEdges axis T)
      (finiteOmegaTerminalImage axis T B)
      (omegaFiniteVoltageExtension axis T f)
      (omegaFiniteVoltageExtension axis T (LocalStar.FTree.harm T B f)) := by
  constructor
  · intro v hv
    obtain ⟨x, hx, hb, he⟩ := hv
    rw [← he]
    rw [omegaFiniteVoltageExtension_at_word axis T
      (LocalStar.FTree.harm T B f) x hx]
    rw [omegaFiniteVoltageExtension_at_word axis T f x hx]
    exact (LocalStar.FTree.harm_spec T hB f).1 x hx hb
  · intro V hV
    have hv : ∀ x : Word (Child b), InL x T.verts →
        B x = true → V (wordToOmega axis x) = f x := by
      intro x hx hb
      have hval := hV (wordToOmega axis x) ⟨x, hx, hb, rfl⟩
      rw [omegaFiniteVoltageExtension_at_word axis T f x hx] at hval
      exact hval
    calc
      omegaEnergyOn axis.idx
          (omegaFiniteVoltageExtension axis T (LocalStar.FTree.harm T B f))
          (omegaFiniteTreeEdges axis T) =
          LocalStar.FTree.energyT T (LocalStar.FTree.harm T B f) :=
        omegaFiniteVoltageExtension_energy axis T (LocalStar.FTree.harm T B f)
      _ ≤ LocalStar.FTree.energyT T (fun w => V (wordToOmega axis w)) :=
        LocalStar.FTree.harm_energy_min T hB f
          (fun w => V (wordToOmega axis w)) hv
      _ = omegaEnergyOn axis.idx V (omegaFiniteTreeEdges axis T) :=
        (finiteTree_energy_eq_omega axis T V).symm

/-- The minimized finite Ω primitive energy equals the *existing* local
DtN boundary quadratic form. This is not a global Ω DtN operator. -/
theorem finiteOmega_harmonic_energy_dtn (axis : Child b)
    (T : LocalStar.FTree b) (B : Word (Child b) → Bool)
    (hB : LocalStar.FTree.BNonempty T B)
    (f : Word (Child b) → QStar) :
    omegaEnergyOn axis.idx
        (omegaFiniteVoltageExtension axis T (LocalStar.FTree.harm T B f))
        (omegaFiniteTreeEdges axis T) =
      LocalStar.sumL T.verts
        (fun x => LocalStar.ind (B x) *
          (f x * LocalStar.FTree.dtn T B f x)) := by
  calc
    omegaEnergyOn axis.idx
        (omegaFiniteVoltageExtension axis T (LocalStar.FTree.harm T B f))
        (omegaFiniteTreeEdges axis T) =
        LocalStar.FTree.energyT T (LocalStar.FTree.harm T B f) :=
      omegaFiniteVoltageExtension_energy axis T (LocalStar.FTree.harm T B f)
    _ = LocalStar.sumL T.verts
        (fun x => LocalStar.ind (B x) *
          (f x * LocalStar.FTree.dtn T B f x)) :=
      (LocalStar.FTree.dtn_energy T hB f).symm

/-- Certified reassemblies of the same blocks have the same minimized
Ω-image energy. No identity with the full global response is inferred. -/
theorem glueChain_finiteOmega_harmonic_energy_reassembly (axis : Child b)
    {T S : LocalStar.FTree b}
    {parts other : List (LocalStar.FTree b)}
    (hT : LocalStar.FTree.GlueChain T parts)
    (hS : LocalStar.FTree.GlueChain S other)
    (same : ∀ A : LocalStar.FTree b, InL A parts ↔ InL A other)
    {B : Word (Child b) → Bool} (hB : LocalStar.FTree.BNonempty T B)
    (f : Word (Child b) → QStar) :
    omegaEnergyOn axis.idx
        (omegaFiniteVoltageExtension axis T (LocalStar.FTree.harm T B f))
        (omegaFiniteTreeEdges axis T) =
      omegaEnergyOn axis.idx
        (omegaFiniteVoltageExtension axis S (LocalStar.FTree.harm S B f))
        (omegaFiniteTreeEdges axis S) := by
  calc
    omegaEnergyOn axis.idx
        (omegaFiniteVoltageExtension axis T (LocalStar.FTree.harm T B f))
        (omegaFiniteTreeEdges axis T) =
        LocalStar.FTree.energyT T (LocalStar.FTree.harm T B f) :=
      omegaFiniteVoltageExtension_energy axis T (LocalStar.FTree.harm T B f)
    _ = LocalStar.FTree.energyT S (LocalStar.FTree.harm S B f) :=
      LocalStar.FTree.glueChain_same_blocks_harm_energy hT hS same hB f
    _ = omegaEnergyOn axis.idx
          (omegaFiniteVoltageExtension axis S (LocalStar.FTree.harm S B f))
          (omegaFiniteTreeEdges axis S) :=
      (omegaFiniteVoltageExtension_energy axis S (LocalStar.FTree.harm S B f)).symm

end LocalGlobalBridge
