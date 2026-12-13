import Rootless_Global.G0j6ConeAndOptimalUniqueness
import Rootless_Global.G0tPrimitiveEdgeCut

namespace LocalStar
namespace Rootless

def omegaSpineConeRetract (z : TreeZ)
    (v : OmegaNode TreeN.zero) : OmegaNode TreeN.zero :=
  if TreeZ.LE z (omegaBase v) then v else OmegaNode.spine z

theorem omegaSpineConeRetract_inside (z : TreeZ)
    (v : OmegaNode TreeN.zero)
    (h : TreeZ.LE z (omegaBase v)) :
    omegaSpineConeRetract z v = v := by
  unfold omegaSpineConeRetract
  rw [ite_eq_left h]

theorem omegaSpineConeRetract_outside (z : TreeZ)
    (v : OmegaNode TreeN.zero)
    (h : ¬ TreeZ.LE z (omegaBase v)) :
    omegaSpineConeRetract z v = OmegaNode.spine z := by
  unfold omegaSpineConeRetract
  rw [ite_eq_right h]

theorem omegaSpineConeRetract_lands (z : TreeZ)
    (v : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero (OmegaNode.spine z)
      (omegaSpineConeRetract z v) := by
  by_cases h : TreeZ.LE z (omegaBase v)
  · rw [omegaSpineConeRetract_inside z v h]
    exact (omegaSpineCone_iff_base_le z v).mpr h
  · rw [omegaSpineConeRetract_outside z v h]
    exact ⟨[], rfl⟩

theorem omegaSpineConeRetract_idempotent (z : TreeZ)
    (v : OmegaNode TreeN.zero) :
    omegaSpineConeRetract z (omegaSpineConeRetract z v) =
      omegaSpineConeRetract z v := by
  have h := omegaSpineConeRetract_lands z v
  exact omegaSpineConeRetract_inside z _
    ((omegaSpineCone_iff_base_le z _).mp h)

theorem omegaSpineConeRetract_inside_step (z : TreeZ)
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (h : TreeZ.LE z (omegaBase v)) :
    omegaSpineConeRetract z (omegaStep TreeN.zero v c) =
      omegaStep TreeN.zero (omegaSpineConeRetract z v) c := by
  have hs : TreeZ.LE z (omegaBase (omegaStep TreeN.zero v c)) :=
    TreeZ.le_trans h (omegaBase_step_mono v c)
  rw [omegaSpineConeRetract_inside z _ hs,
    omegaSpineConeRetract_inside z _ h]

theorem omegaSpineConeRetract_outside_step (z : TreeZ)
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (h : ¬ TreeZ.LE z (omegaBase v)) :
    omegaSpineConeRetract z (omegaStep TreeN.zero v c) =
      omegaSpineConeRetract z v := by
  rw [omegaSpineConeRetract_outside z v h]
  by_cases hs : TreeZ.LE z (omegaBase (omegaStep TreeN.zero v c))
  · have hv : ¬ OmegaInCone TreeN.zero (OmegaNode.spine z) v :=
      fun hn => h ((omegaSpineCone_iff_base_le z v).mp hn)
    have hn : OmegaInCone TreeN.zero (OmegaNode.spine z)
        (omegaStep TreeN.zero v c) :=
      (omegaSpineCone_iff_base_le z _).mpr hs
    have he := omegaCone_entry_is_root TreeN.zero
      (OmegaNode.spine z) v c hv hn
    rw [omegaSpineConeRetract_inside z _ hs, he]
  · exact omegaSpineConeRetract_outside z _ hs

theorem omegaSpineConeRetract_edge (z : TreeZ)
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaSpineConeRetract z (omegaStep TreeN.zero v c) =
        omegaSpineConeRetract z v ∨
      omegaSpineConeRetract z (omegaStep TreeN.zero v c) =
        omegaStep TreeN.zero (omegaSpineConeRetract z v) c := by
  by_cases h : TreeZ.LE z (omegaBase v)
  · exact Or.inr (omegaSpineConeRetract_inside_step z v c h)
  · exact Or.inl (omegaSpineConeRetract_outside_step z v c h)

end Rootless
end LocalStar
