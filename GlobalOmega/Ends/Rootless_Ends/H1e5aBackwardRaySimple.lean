import Rootless_Ends.H1e4bGlobalCompleteness

namespace LocalStar
namespace Rootless

theorem omegaHeight_parent (axis : TreeN) (v : OmegaNode axis) :
    omegaHeight axis (omegaParent axis v) + TreeZ.oneZ = omegaHeight axis v := by
  rw [← omegaHeight_step axis (omegaParent axis v) (omegaIncoming axis v)]
  rw [omegaStep_parent]

theorem omegaOfN_succ (n : TreeN) :
    TreeZ.ofN (TreeN.succ n) = TreeZ.oneZ + TreeZ.ofN n := by
  calc
    TreeZ.ofN (TreeN.succ n) = TreeZ.ofN (TreeN.one + n) := rfl
    _ = TreeZ.ofN TreeN.one + TreeZ.ofN n := TreeZ.ofN_add TreeN.one n
    _ = TreeZ.oneZ + TreeZ.ofN n := rfl

theorem omegaHeight_parentIter (axis : TreeN) (v : OmegaNode axis) :
    ∀ n : TreeN,
      omegaHeight axis (omegaParentIter axis v n) + TreeZ.ofN n =
        omegaHeight axis v := by
  intro n
  induction n with
  | nil =>
      change omegaHeight axis v + TreeZ.ofN TreeN.zero = omegaHeight axis v
      rw [TreeZ.ofN_zero, CSR.add_zero]
  | cons c n ih =>
      cases c
      change omegaHeight axis (omegaParent axis (omegaParentIter axis v n)) +
        TreeZ.ofN (TreeN.succ n) = omegaHeight axis v
      calc
        omegaHeight axis (omegaParent axis (omegaParentIter axis v n)) +
            TreeZ.ofN (TreeN.succ n) =
            (omegaHeight axis (omegaParent axis (omegaParentIter axis v n)) +
              TreeZ.oneZ) + TreeZ.ofN n := by
                rw [omegaOfN_succ, ← TreeZ.add_assoc']
        _ = omegaHeight axis (omegaParentIter axis v n) + TreeZ.ofN n :=
          congrArg (fun z : TreeZ => z + TreeZ.ofN n)
            (omegaHeight_parent axis (omegaParentIter axis v n))
        _ = omegaHeight axis v := ih

theorem omegaParentIter_injective (axis : TreeN) (v : OmegaNode axis)
    {m n : TreeN} (h : omegaParentIter axis v m = omegaParentIter axis v n) :
    m = n := by
  have hm := omegaHeight_parentIter axis v m
  have hn := omegaHeight_parentIter axis v n
  rw [h] at hm
  have he : omegaHeight axis (omegaParentIter axis v n) + TreeZ.ofN m =
      omegaHeight axis (omegaParentIter axis v n) + TreeZ.ofN n := hm.trans hn.symm
  exact TreeZ.ofN_injective (CRing.add_left_cancel he)

theorem omegaParentIter_primitive_edge (axis : TreeN)
    (v : OmegaNode axis) (n : TreeN) :
    omegaStep axis (omegaParentIter axis v (TreeN.succ n))
      (omegaIncoming axis (omegaParentIter axis v n)) =
        omegaParentIter axis v n := by
  rw [omegaParentIter_succ]
  exact omegaStep_parent axis (omegaParentIter axis v n)

end Rootless
end LocalStar

