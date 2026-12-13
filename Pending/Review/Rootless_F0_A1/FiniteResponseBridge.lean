import LocalStar.TreeStars

namespace LocalStar
namespace FTree

variable {b : TreeN}

theorem schur_of_actual_stars_eq_dtn
    (T : FTree b) {B : Word (Child b) → Bool}
    (hB : T.BNonempty B) {l : List (Word (Child b))}
    (hl : T.ValidSchedule B l) (x y : Word (Child b)) :
    schurSeq
        (fun u w => sumL T.verts (fun v => starOp T v u w)) l x y =
      T.dtnMat B x y := by
  have hstar : ∀ u w : Word (Child b),
      sumL T.verts (fun v => starOp T v u w) = T.lapT u w := by
    intro u w
    calc
      sumL T.verts (fun v => starOp T v u w) =
          sumL T.verts (fun v => starT T v u w) := by
            apply sumL_congr
            intro v hv
            exact starOp_eq_starT T v u w
      _ = T.lapT u w := (lapT_assembly T u w).symm
  calc
    schurSeq (fun u w => sumL T.verts (fun v => starOp T v u w)) l x y =
        schurSeq T.lapT l x y := schurSeq_congr l hstar x y
    _ = T.dtnMat B x y := schur_eq_dtn T hB hl x y

end FTree
end LocalStar

