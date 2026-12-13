import Rootless_Global.G290BalancedCylinderCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaWordLevelSum_sumC (b n : TreeN)
    (f : Child b → Word (Child b) → QStar) :
    FinSum.sumC b (fun c => omegaWordLevelSum b n (f c)) =
      omegaWordLevelSum b n (fun w => FinSum.sumC b (fun c => f c w)) := by
  induction n generalizing f with
  | nil => rfl
  | cons x n ih =>
      cases x
      change FinSum.sumC b (fun c => FinSum.sumC b (fun d =>
        omegaWordLevelSum b n (fun w => f c (d :: w)))) =
        FinSum.sumC b (fun d => omegaWordLevelSum b n
          (fun w => FinSum.sumC b (fun c => f c (d :: w))))
      rw [FinSum.sumC_swap]
      apply FinSum.sumC_congr
      intro d
      exact ih (fun c w => f c (d :: w))

theorem omegaWordLevelSum_succ_front (b n : TreeN)
    (f : Word (Child b) → QStar) :
    omegaWordLevelSum b (TreeN.succ n) f =
      omegaWordLevelSum b n (fun w => FinSum.sumC b (fun c => f (c :: w))) := by
  induction n generalizing f with
  | nil => rfl
  | cons x n ih =>
      cases x
      change FinSum.sumC b (fun c => omegaWordLevelSum b (TreeN.succ n)
        (fun w => f (c :: w))) =
        FinSum.sumC b (fun d => omegaWordLevelSum b n
          (fun w => FinSum.sumC b (fun c => f (c :: d :: w))))
      have h : FinSum.sumC b (fun c => omegaWordLevelSum b (TreeN.succ n)
          (fun w => f (c :: w))) =
          FinSum.sumC b (fun c => omegaWordLevelSum b n
            (fun w => FinSum.sumC b (fun d => f (c :: d :: w)))) := by
        apply FinSum.sumC_congr
        intro c
        exact ih (fun w => f (c :: w))
      rw [h, omegaWordLevelSum_sumC, omegaWordLevelSum_sumC]
      apply omegaWordLevelSum_congr
      intro w
      exact FinSum.sumC_swap b b (fun c d => f (c :: d :: w))

def omegaBalancedShellCurrent (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (n : TreeN) : QStar :=
  omegaWordLevelSum (TreeN.succ b) n (fun w =>
    FinSum.sumC (TreeN.succ b) (fun c =>
      omegaBalancedCylinderCurrent b z label hl amplitude w c))

theorem omegaBalancedShellCurrent_succ (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (n : TreeN) :
    omegaBalancedShellCurrent b z label hl amplitude (TreeN.succ n) =
      omegaBalancedShellCurrent b z label hl amplitude n := by
  unfold omegaBalancedShellCurrent
  rw [omegaWordLevelSum_succ_front]
  apply omegaWordLevelSum_congr
  intro w
  apply FinSum.sumC_congr
  intro c
  exact omegaBalancedCylinderCurrent_children b z label hl amplitude w c

theorem omegaBalancedShellCurrent_conserved (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (n : TreeN) :
    omegaBalancedShellCurrent b z label hl amplitude n =
      omegaBalancedRootCurrent b z label hl amplitude := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      exact (omegaBalancedShellCurrent_succ b z label hl amplitude n).trans ih

theorem omegaBalancedShellCurrent_zero (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (n : TreeN) :
    omegaBalancedShellCurrent b z label hl amplitude n = 𝟘 := by
  rw [omegaBalancedShellCurrent_conserved]
  exact omegaBalancedRootCurrent_zero b z label hl amplitude hbal

end Rootless
end LocalStar
