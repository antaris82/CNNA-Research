import Rootless_F0_A0.PrimitiveOmegaCore

namespace LocalStar
namespace Rootless

variable {b : TreeN} {axis : Child b}

def omegaTranslate (axis : TreeN) (t : TreeZ) :
    OmegaNode axis → OmegaNode axis
  | .spine z => .spine (z + t)
  | .side z c hc w => .side (z + t) c hc w

theorem omegaTranslate_step (axis : TreeN) (t : TreeZ)
    (v : OmegaNode axis) (c : TreeN) :
    omegaTranslate axis t (omegaStep axis v c) =
      omegaStep axis (omegaTranslate axis t v) c := by
  cases v with
  | spine z =>
      by_cases h : c = axis
      · simp only [omegaStep, dite_eq_left h, omegaTranslate]
        congr 1
        calc
          (z + TreeZ.oneZ) + t = z + (TreeZ.oneZ + t) :=
            TreeZ.add_assoc' z TreeZ.oneZ t
          _ = z + (t + TreeZ.oneZ) := by
            rw [TreeZ.add_comm' TreeZ.oneZ t]
          _ = (z + t) + TreeZ.oneZ :=
            (TreeZ.add_assoc' z t TreeZ.oneZ).symm
      · simp only [omegaStep, dite_eq_right h, omegaTranslate]
  | side z d hd w => rfl

theorem omegaTranslate_descend (axis : TreeN) (t : TreeZ)
    (v : OmegaNode axis) (w : Word TreeN) :
    omegaTranslate axis t (omegaDescend axis v w) =
      omegaDescend axis (omegaTranslate axis t v) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change omegaTranslate axis t (omegaStep axis (omegaDescend axis v w) c) =
        omegaStep axis (omegaDescend axis (omegaTranslate axis t v) w) c
      rw [omegaTranslate_step, ih]

theorem omegaTranslate_cancel_base (z t : TreeZ) :
    (z + t) + -t = z := by
  calc
    (z + t) + -t = z + (t + -t) := TreeZ.add_assoc' z t (-t)
    _ = z + (-t + t) := by rw [TreeZ.add_comm' t (-t)]
    _ = z + TreeZ.zeroZ := by rw [TreeZ.neg_add_cancel']
    _ = z := by rw [TreeZ.add_comm' z TreeZ.zeroZ, TreeZ.zero_add']

theorem omegaTranslate_inverse (axis : TreeN) (t : TreeZ)
    (v : OmegaNode axis) :
    omegaTranslate axis (-t) (omegaTranslate axis t v) = v := by
  cases v with
  | spine z =>
      change OmegaNode.spine ((z + t) + -t) = OmegaNode.spine z
      rw [omegaTranslate_cancel_base]
  | side z c hc w =>
      change OmegaNode.side ((z + t) + -t) c hc w =
        OmegaNode.side z c hc w
      rw [omegaTranslate_cancel_base]

theorem omegaTranslate_injective (axis : TreeN) (t : TreeZ) :
    Function.Injective (omegaTranslate axis t) := by
  intro u v h
  have ht := congrArg (omegaTranslate axis (-t)) h
  rw [omegaTranslate_inverse, omegaTranslate_inverse] at ht
  exact ht


theorem omegaTranslate_cancel_base_left (z t : TreeZ) :
    (z + -t) + t = z := by
  calc
    (z + -t) + t = z + (-t + t) := TreeZ.add_assoc' z (-t) t
    _ = z + TreeZ.zeroZ := by rw [TreeZ.neg_add_cancel']
    _ = z := by rw [TreeZ.add_comm' z TreeZ.zeroZ, TreeZ.zero_add']

theorem omegaTranslate_surjective (axis : TreeN) (t : TreeZ) :
    Function.Surjective (omegaTranslate axis t) := by
  intro v
  refine ⟨omegaTranslate axis (-t) v, ?_⟩
  cases v with
  | spine z =>
      change OmegaNode.spine ((z + -t) + t) = OmegaNode.spine z
      rw [omegaTranslate_cancel_base_left]
  | side z c hc w =>
      change OmegaNode.side ((z + -t) + t) c hc w =
        OmegaNode.side z c hc w
      rw [omegaTranslate_cancel_base_left]

theorem omegaTranslate_bijective (axis : TreeN) (t : TreeZ) :
    Function.Injective (omegaTranslate axis t) ∧
      Function.Surjective (omegaTranslate axis t) :=
  ⟨omegaTranslate_injective axis t, omegaTranslate_surjective axis t⟩

theorem omegaTranslate_node (axis : Child b) (t : TreeZ)
    (v : Node b axis) :
    omegaTranslate axis.idx t (omegaNode axis v) =
      omegaNode axis (translate axis t v) := by
  cases v with
  | spine z => rfl
  | side z c hc w => rfl

end Rootless
end LocalStar
