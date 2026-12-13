import Phase3_0111.AlignedResidual
import Rootless_Global.G441ShiftedHaarBoundaryData

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3dj_aligned_anchor_exists (o : OmegaNode TreeN.zero) (b : TreeN)
    (w t : R248Word b) (c : Child (r248Arity b)) :
    ∃ (r : OmegaNode TreeN.zero) (c' : Child (r248Arity b)) (w' : R248Word b),
      OmegaHaarAnchorLE (r249Base r b) (r249Base o b) ∧
      omegaSelectedWordNode TreeN.zero r (c'::w') =
        omegaSelectedWordNode TreeN.zero o (appL t (c::w)) ∧
      Word.depth (c'::w') = Word.depth (c::w) := by
  have hd : Word.depth (appL t (c::w)) = Word.depth (c::w) + Word.depth t := by
    rw [WordAlg.depth_appL,TreeN.add_comm]
  obtain ⟨y,u,hy,_,he,_⟩ :=
    omegaHaarCylinder_split (Word.depth (c::w)) (Word.depth t) (appL t (c::w)) hd
  cases y with
  | nil => cases hy
  | cons c' w' =>
    let r := omegaSelectedWordNode TreeN.zero o u
    refine ⟨r,c',w',?_,?_,hy⟩
    · exact ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image TreeN.zero o _ r).mpr ⟨u,rfl⟩⟩
    · rw [he,omegaSelectedWordNode_appL] <;> rfl

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3dj_aligned_anchor_exists
