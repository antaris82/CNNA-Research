import Rootless_Global.G0eGaugeResponseDomain
import Rootless_Global.G0dOmegaTranslation

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

def omegaChartTerminalAt (C : OmegaFiniteResponseChart b axis)
    (v : OmegaNode axis.idx) : Prop :=
  ∃ w : Word (Child b),
    ListOps.InL w C.terminals.list ∧ omegaChartVertex C w = v

theorem omegaChartVertex_origin_eq
    (C D : OmegaFiniteResponseChart b axis)
    (hOrigin : C.origin = D.origin)
    (w : Word (Child b)) :
    omegaChartVertex C w = omegaChartVertex D w := by
  unfold omegaChartVertex
  rw [hOrigin]

theorem omegaChartTerminalAt_translate
    (C : OmegaFiniteResponseChart b axis)
    (t : TreeZ) (v : OmegaNode axis.idx) :
    omegaChartTerminalAt (omegaChartTranslate C t) (omegaTranslate axis.idx t v) ↔
      omegaChartTerminalAt C v := by
  constructor
  · intro h
    obtain ⟨w, hw, hvertex⟩ := h
    refine ⟨w, hw, ?_⟩
    apply omegaTranslate_injective axis.idx t
    calc
      omegaTranslate axis.idx t (omegaChartVertex C w) =
          omegaChartVertex (omegaChartTranslate C t) w :=
            omegaChartTranslate_vertex C t w
      _ = omegaTranslate axis.idx t v := hvertex
  · intro h
    obtain ⟨w, hw, hvertex⟩ := h
    refine ⟨w, hw, ?_⟩
    calc
      omegaChartVertex (omegaChartTranslate C t) w =
          omegaTranslate axis.idx t (omegaChartVertex C w) :=
            (omegaChartTranslate_vertex C t w).symm
      _ = omegaTranslate axis.idx t v :=
            congrArg (omegaTranslate axis.idx t) hvertex

theorem omegaChartSupport_same_origin
    (C D : OmegaFiniteResponseChart b axis)
    (hOrigin : C.origin = D.origin)
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v)
    (w : Word (Child b)) :
    ListOps.InL w C.terminals.list ↔
      ListOps.InL w D.terminals.list := by
  constructor
  · intro hw
    obtain ⟨z, hz, hvertex⟩ :=
      (hSupport (omegaChartVertex C w)).mp ⟨w, hw, rfl⟩
    have hcoords : w = z := omegaChartVertex_injective C (by
      calc
        omegaChartVertex C w = omegaChartVertex D z := hvertex.symm
        _ = omegaChartVertex C z :=
          (omegaChartVertex_origin_eq C D hOrigin z).symm)
    exact hcoords.symm ▸ hz
  · intro hw
    obtain ⟨z, hz, hvertex⟩ :=
      (hSupport (omegaChartVertex D w)).mpr ⟨w, hw, rfl⟩
    have hcoords : w = z := omegaChartVertex_injective D (by
      calc
        omegaChartVertex D w = omegaChartVertex C z := hvertex.symm
        _ = omegaChartVertex D z :=
          omegaChartVertex_origin_eq C D hOrigin z)
    exact hcoords.symm ▸ hz

theorem omegaChartResponse_same_origin
    (C D : OmegaFiniteResponseChart b axis)
    (hOrigin : C.origin = D.origin)
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v)
    (x y : Word (Child b)) :
    omegaChartResponse C x y = omegaChartResponse D x y :=
  omegaChartResponse_enum_independent C D
    (omegaChartSupport_same_origin C D hOrigin hSupport) x y

theorem omegaChartResponse_same_origin_global_entry
    (C D : OmegaFiniteResponseChart b axis)
    (hOrigin : C.origin = D.origin)
    (hSupport : ∀ v : OmegaNode axis.idx,
      omegaChartTerminalAt C v ↔ omegaChartTerminalAt D v)
    (x y x' y' : Word (Child b))
    (hx : omegaChartVertex C x = omegaChartVertex D x')
    (hy : omegaChartVertex C y = omegaChartVertex D y') :
    omegaChartResponse C x y = omegaChartResponse D x' y' := by
  have hxx : x = x' := omegaChartVertex_injective C
    (hx.trans (omegaChartVertex_origin_eq C D hOrigin x').symm)
  have hyy : y = y' := omegaChartVertex_injective C
    (hy.trans (omegaChartVertex_origin_eq C D hOrigin y').symm)
  cases hxx
  cases hyy
  exact omegaChartResponse_same_origin C D hOrigin hSupport x y

end Rootless
end LocalStar

