import LocalStar.GlueChainOwnership

open ListOps

namespace LocalStar
namespace FTree

variable {b : TreeN}

/-- Two certified assemblies from exactly the same input block list have
 the same vertex support. This does not assert equality of FTree records. -/
theorem glueChain_same_parts_vertices
    {T S : FTree b} {parts : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S parts)
    (x : Word (Child b)) :
    InL x T.verts ↔ InL x S.verts :=
  (glueChain_vertices hT x).trans (glueChain_vertices hS x).symm

/-- Primitive edge supports are likewise independent of the chosen
 certified assembly of the same ordered block list. -/
theorem glueChain_same_parts_edges
    {T S : FTree b} {parts : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S parts)
    (e : Word.Edge (Child b)) :
    InL e T.edges ↔ InL e S.edges :=
  (glueChain_edges hT e).trans (glueChain_edges hS e).symm

/-- Invariance of the primitive edge energy, for any potential. -/
theorem glueChain_same_parts_energy
    {T S : FTree b} {parts : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S parts)
    (U : Word (Child b) → QStar) :
    energyT T U = energyT S U :=
  (glueChain_energy hT U).trans (glueChain_energy hS U).symm

/-- Invariance of the finite Laplace matrix on the common word carrier. -/
theorem glueChain_same_parts_laplacian
    {T S : FTree b} {parts : List (FTree b)}
    (hT : GlueChain T parts) (hS : GlueChain S parts)
    (x y : Word (Child b)) :
    lapT T x y = lapT S x y :=
  (glueChain_laplacian hT x y).trans (glueChain_laplacian hS x y).symm

end FTree
end LocalStar
