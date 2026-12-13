import Rootless_Global.G31ConfluentOrderedPath
import Rootless_Global.G22SpineTranslationCovariance

open ListOps

namespace LocalStar
namespace Rootless

/-- Primitive incoming labels are unaffected by a coordinate shift of the
    spine origin. -/
theorem omegaTranslate_incoming (t : TreeZ) (v : OmegaNode TreeN.zero) :
    omegaIncoming TreeN.zero (omegaTranslate TreeN.zero t v) =
      omegaIncoming TreeN.zero v := by
  cases v with
  | spine z => rfl
  | side z c hc w => cases w <;> rfl

/-- The parent map commutes with primitive spine translations. -/
theorem omegaTranslate_parent (t : TreeZ) (v : OmegaNode TreeN.zero) :
    omegaTranslate TreeN.zero t (omegaParent TreeN.zero v) =
      omegaParent TreeN.zero (omegaTranslate TreeN.zero t v) := by
  cases v with
  | spine z =>
      change OmegaNode.spine ((z + -TreeZ.oneZ) + t) =
        OmegaNode.spine ((z + t) + -TreeZ.oneZ)
      congr 1
      calc
        (z + -TreeZ.oneZ) + t = z + (-TreeZ.oneZ + t) :=
          TreeZ.add_assoc' z (-TreeZ.oneZ) t
        _ = z + (t + -TreeZ.oneZ) := by
          rw [TreeZ.add_comm' (-TreeZ.oneZ) t]
        _ = (z + t) + -TreeZ.oneZ :=
          (TreeZ.add_assoc' z t (-TreeZ.oneZ)).symm
  | side z d hd w =>
      cases w with
      | nil => rfl
      | cons c w => rfl

/-- Backward trajectories transform equivariantly under spine shifts. -/
theorem omegaTranslate_parentIter (t : TreeZ) (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN,
      omegaTranslate TreeN.zero t (omegaParentIter TreeN.zero v n) =
        omegaParentIter TreeN.zero (omegaTranslate TreeN.zero t v) n := by
  intro n
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change omegaTranslate TreeN.zero t
          (omegaParent TreeN.zero (omegaParentIter TreeN.zero v n)) =
        omegaParent TreeN.zero
          (omegaParentIter TreeN.zero (omegaTranslate TreeN.zero t v) n)
      rw [omegaTranslate_parent, ih]

/-- Ω cone containment is invariant in both directions under actual
    primitive translations, not just a change of notation. -/
theorem omegaTranslate_cone_iff (t : TreeZ)
    (root v : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero (omegaTranslate TreeN.zero t root)
      (omegaTranslate TreeN.zero t v) ↔
      OmegaInCone TreeN.zero root v := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h
    have hshift := congrArg (omegaTranslate TreeN.zero (-t)) hw
    simp only [← omegaTranslate_descend, omegaTranslate_inverse] at hshift
    exact ⟨w, hshift⟩
  · intro h
    obtain ⟨w, hw⟩ := h
    refine ⟨w, ?_⟩
    rw [← omegaTranslate_descend, hw]

/-- An actual certified confluent path transports to a certified path
    with the same primitive lengths under every spine shift. -/
def omegaTranslateConfluentPath (t : TreeZ)
    {u v : OmegaNode TreeN.zero} (p : OmegaConfluentPath u v) :
    OmegaConfluentPath (omegaTranslate TreeN.zero t u)
      (omegaTranslate TreeN.zero t v) := by
  refine ⟨omegaTranslate TreeN.zero t p.meet,
    p.leftLength, p.rightLength, ?_, ?_, ?_⟩
  · rw [← omegaTranslate_parentIter, p.leftAt]
  · rw [← omegaTranslate_parentIter, p.rightAt]
  · intro root hru hrv
    let oldRoot := omegaTranslate TreeN.zero (-t) root
    have hroot : root = omegaTranslate TreeN.zero t oldRoot := by
      change root = omegaTranslate TreeN.zero t
        (omegaTranslate TreeN.zero (-t) root)
      exact (omegaTranslate_rightInverse TreeN.zero t root).symm
    have hu : OmegaInCone TreeN.zero oldRoot u := by
      apply (omegaTranslate_cone_iff t oldRoot u).mp
      rw [← hroot]
      exact hru
    have hv : OmegaInCone TreeN.zero oldRoot v := by
      apply (omegaTranslate_cone_iff t oldRoot v).mp
      rw [← hroot]
      exact hrv
    have hc := (omegaTranslate_cone_iff t oldRoot p.meet).mpr
      (p.minimal oldRoot hu hv)
    rw [← hroot] at hc
    exact hc

/-- The primitive graph distance furnished by a confluent certificate is
    invariant under every coordinate translation of the chosen spine. -/
theorem omegaConfluentDistance_translate (t : TreeZ)
    {u v : OmegaNode TreeN.zero} (p : OmegaConfluentPath u v) :
    omegaConfluentDistance (omegaTranslateConfluentPath t p) =
      omegaConfluentDistance p := rfl

end Rootless
end LocalStar
