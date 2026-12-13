import LocalStar.GlueChainEnergySupport
import LocalStar.TreeDirichlet

open ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

/-- A common nonempty terminal set remains nonempty when the same certified
blocks are reassembled, independently of the order of the blocks. -/
theorem glueChain_same_blocks_terminal_nonempty
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) :
    BNonempty S B := by
  obtain ⟨x, hx, hb⟩ := hB
  exact ⟨x, (glueChain_same_block_support_vertices hT hS same x).mp hx, hb⟩

/-- Certified reassembly preserves the actual finite DtN matrix, for the
same terminal predicate on the same addressed vertex carrier. -/
theorem glueChain_same_blocks_dtnMat
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (x y : Word (Child b)) :
    dtnMat T B x y = dtnMat S B x y :=
  dtnMat_congr_verts
    (fun z => glueChain_same_block_support_vertices hT hS same z) hB x y

/-- The two harmonic extensions agree on their common finite vertex
support; this uses the already established finite Dirichlet uniqueness. -/
theorem glueChain_same_blocks_harm
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) :
    ∀ x, InL x T.verts → harm T B f x = harm S B f x := by
  let hv : ∀ z, InL z T.verts ↔ InL z S.verts :=
    fun z => glueChain_same_block_support_vertices hT hS same z
  have hBS : BNonempty S B :=
    glueChain_same_blocks_terminal_nonempty hT hS same hB
  have hs := harm_spec S hBS f
  have hh : IsHarm T B f (harm S B f) := by
    constructor
    · intro z hz hb
      exact hs.1 z ((hv z).mp hz) hb
    · intro z hz hb
      rw [actT_congr_verts hv]
      exact hs.2 z ((hv z).mp hz) hb
  exact harm_eq T hB hh

/-- In particular, the minimized primitive Dirichlet energies coincide
for certified assemblies of the same finite blocks. -/
theorem glueChain_same_blocks_harm_energy
    {T S : FTree b} {parts other : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S other)
    (same : ∀ A : FTree b, InL A parts ↔ InL A other)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) :
    energyT T (harm T B f) = energyT S (harm S B f) := by
  let hv : ∀ z, InL z T.verts ↔ InL z S.verts :=
    fun z => glueChain_same_block_support_vertices hT hS same z
  calc
    energyT T (harm T B f) = energyT T (harm S B f) :=
      energyT_congr_fun T (glueChain_same_blocks_harm hT hS same hB f)
    _ = energyT S (harm S B f) :=
      energyT_congr_verts hv (harm S B f)

end FTree
end LocalStar
