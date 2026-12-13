import Rootless_Global.G0cFiniteResponseCharts
import Rootless_Global.G0dPrimitiveTranslation

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

def omegaChartTranslate (C : OmegaFiniteResponseChart b axis) (t : TreeZ) :
    OmegaFiniteResponseChart b axis where
  origin := C.origin + t
  terminals := C.terminals

theorem omegaChartTranslate_vertex (C : OmegaFiniteResponseChart b axis)
    (t : TreeZ) (w : Word (Child b)) :
    omegaTranslate axis.idx t (omegaChartVertex C w) =
      omegaChartVertex (omegaChartTranslate C t) w := by
  unfold omegaChartVertex omegaChartTranslate
  rw [omegaTranslate_node, translate_descend]
  rfl

theorem omegaChartTranslate_response (C : OmegaFiniteResponseChart b axis)
    (t : TreeZ) (x y : Word (Child b)) :
    omegaChartResponse (omegaChartTranslate C t) x y =
      omegaChartResponse C x y := by
  rfl

end Rootless
end LocalStar

