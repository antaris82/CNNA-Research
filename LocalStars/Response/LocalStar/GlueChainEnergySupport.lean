import LocalStar.GlueChainSupportUniversal
import LocalStar.TreeSchur

open ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

/-- Finite unit-edge energy depends on the actual assembled vertex support,
not the order or multiplicity of the list of certified input blocks. -/
theorem glueChain_same_blocks_energy
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    (U : Word (Child b) → QStar) :
    energyT T U = energyT S U :=
  energyT_congr_verts
    (fun x => glueChain_same_block_support_vertices hT hS same x) U

/-- The corresponding primitive Kirchhoff matrix is invariant as well.
This is not an identification of effective Schur or DtN responses. -/
theorem glueChain_same_blocks_laplacian
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    (x y : Word (Child b)) :
    lapT T x y = lapT S x y :=
  lapT_congr_verts
    (fun z => glueChain_same_block_support_vertices hT hS same z) x y

/-- Consequently the Kirchhoff action on the common ambient word carrier
is unchanged, provided both certified assemblies have the same blocks. -/
theorem glueChain_same_blocks_action
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    (U : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T U x = actT S U x :=
  actT_congr_verts
    (fun z => glueChain_same_block_support_vertices hT hS same z) U x

/-- A certified assembly's primitive energy is determined by voltage data
on the actual vertices of its input blocks, not by values elsewhere. -/
theorem glueChain_energy_from_block_voltages
    {T : FTree b} {parts : List (FTree b)}
    (h : GlueChain T parts)
    (U V : Word (Child b) → QStar)
    (agree : ∀ A : FTree b, InL A parts →
      ∀ w : Word (Child b), InL w A.verts → U w = V w) :
    energyT T U = energyT T V := by
  apply energyT_congr_fun T
  intro w hw
  obtain ⟨A, hA, hwA⟩ := (glueChain_vertices h w).mp hw
  exact agree A hA w hwA

end FTree
end LocalStar
