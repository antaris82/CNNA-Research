import Rootless_Global.G725OmegaWordGradedShift
import Rootless_Ends.H1cForwardSeparation
import Rootless_Global.G259SelectedWordSector

open CSR CRing ListOps

namespace LocalStar
namespace Rootless

theorem r188TipStep_word (axis : TreeN) (v : OmegaNode axis) (w : Word TreeN) (c : TreeN) :
    omegaStep axis (omegaDescend axis v w) c = omegaDescend axis v (c :: w) := rfl

theorem r188BaseStep_word (axis : TreeN) (v : OmegaNode axis) (w : Word TreeN) (c : TreeN) :
    omegaDescend axis (omegaStep axis v c) w = omegaDescend axis v (w ++ [c]) :=
  (omega_descend_append_one axis v w c).symm

theorem r188TipBase_distinct (axis : TreeN) (v : OmegaNode axis) (c d : TreeN) (h : c ≠ d) :
    omegaStep axis (omegaStep axis v d) c ≠ omegaStep axis (omegaStep axis v c) d := by
  intro he
  exact h (omega_child_edge_unique axis he).2

theorem r188TipStep_child_separation (axis : TreeN) (v : OmegaNode axis) (c d : TreeN) (h : c ≠ d)
    (x : OmegaNode axis) :
    ¬ (OmegaInCone axis (omegaStep axis v c) x ∧
       OmegaInCone axis (omegaStep axis (omegaStep axis v d) c) x) := by
  intro hx
  obtain ⟨w,hw⟩ := hx.2
  have hw' : omegaDescend axis (omegaStep axis v d) (w ++ [c]) = x :=
    (omega_descend_append_one axis (omegaStep axis v d) w c).trans hw
  exact omega_distinct_child_cones axis v c d h x ⟨hx.1,⟨w ++ [c],hw'⟩⟩

theorem r188ChartStep_preserves_word_edge (axis : TreeN) (v : OmegaNode axis) (w : Word TreeN) (c d : TreeN) :
    omegaDescend axis (omegaStep axis v c) (d :: w) =
      omegaStep axis (omegaDescend axis (omegaStep axis v c) w) d := rfl

def r188ChartRel (axis : TreeN) (v t x y : OmegaNode axis) : Prop :=
  ∃ w : Word TreeN, omegaDescend axis v w = x ∧ omegaDescend axis t w = y

theorem r188ChartRel_total (axis : TreeN) (v t x : OmegaNode axis)
    (h : OmegaInCone axis v x) : ∃ y, r188ChartRel axis v t x y := by
  obtain ⟨w,hw⟩ := h
  exact ⟨omegaDescend axis t w,w,hw,rfl⟩

theorem r188ChartRel_symm (axis : TreeN) (v t x y : OmegaNode axis)
    (h : r188ChartRel axis v t x y) : r188ChartRel axis t v y x := by
  obtain ⟨w,hx,hy⟩ := h
  exact ⟨w,hy,hx⟩

theorem r188ChartRel_unique (axis : TreeN) (v t x y z : OmegaNode axis)
    (hy : r188ChartRel axis v t x y) (hz : r188ChartRel axis v t x z) : y = z := by
  obtain ⟨u,hxu,hy⟩ := hy
  obtain ⟨w,hxw,hz⟩ := hz
  have he := omegaDescend_word_injective axis v u w (hxu.trans hxw.symm)
  rw [he] at hy
  exact hy.symm.trans hz

theorem r188ChartRel_step (axis : TreeN) (v t x y : OmegaNode axis) (c : TreeN)
    (h : r188ChartRel axis v t x y) : r188ChartRel axis v t (omegaStep axis x c) (omegaStep axis y c) := by
  obtain ⟨w,hx,hy⟩ := h
  exact ⟨c :: w, congrArg (fun u => omegaStep axis u c) hx, congrArg (fun u => omegaStep axis u c) hy⟩

theorem r188ChartRel_height (axis : TreeN) (v t x y : OmegaNode axis)
    (h : r188ChartRel axis v t x y) : omegaObserverRelativeHeight axis v x = omegaObserverRelativeHeight axis t y := by
  obtain ⟨w,hx,hy⟩ := h
  calc
    omegaObserverRelativeHeight axis v x = omegaObserverRelativeHeight axis v (omegaDescend axis v w) := congrArg (omegaObserverRelativeHeight axis v) hx.symm
    _ = TreeZ.ofN (Word.depth w) := by
      rw [omegaObserverRelativeHeight_descend,omegaObserverRelativeHeight_origin,TreeZ.zero_add']
    _ = omegaObserverRelativeHeight axis t (omegaDescend axis t w) := by
      rw [omegaObserverRelativeHeight_descend,omegaObserverRelativeHeight_origin,TreeZ.zero_add']
    _ = omegaObserverRelativeHeight axis t y := congrArg (omegaObserverRelativeHeight axis t) hy

end Rootless
end LocalStar
