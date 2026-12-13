import Rootless_Global.G296BalancedShellCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaProjectiveCylinderCurrent (b : TreeN) (J : Word (Child b) → QStar) : Prop :=
  ∀ w, FinSum.sumC b (fun c => J (c :: w)) = J w

theorem omegaProjectiveCylinderCurrent_descendants
    (b : TreeN) (J : Word (Child b) → QStar)
    (hJ : OmegaProjectiveCylinderCurrent b J)
    (n : TreeN) (w : Word (Child b)) :
    omegaWordLevelSum b n (fun u => J (appL u w)) = J w := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change omegaWordLevelSum b (TreeN.succ n) (fun u => J (appL u w)) = J w
    rw [omegaWordLevelSum_succ_front]
    have h : omegaWordLevelSum b n (fun u =>
      FinSum.sumC b (fun d => J (appL (d :: u) w))) =
      omegaWordLevelSum b n (fun u => J (appL u w)) := by
      apply omegaWordLevelSum_congr
      intro u
      exact hJ (appL u w)
    rw [h]
    exact ih

inductive OmegaCylinderRefinement (b : TreeN) : Word (Child b) → Type where
  | leaf (w : Word (Child b)) : OmegaCylinderRefinement b w
  | split (w : Word (Child b))
      (children : ∀ c : Child b, OmegaCylinderRefinement b (c :: w)) :
      OmegaCylinderRefinement b w

def omegaCylinderRefinementSum {b : TreeN} (J : Word (Child b) → QStar) :
    {w : Word (Child b)} → OmegaCylinderRefinement b w → QStar
  | _, .leaf w => J w
  | _, .split _ children => FinSum.sumC b (fun c => omegaCylinderRefinementSum J (children c))

theorem omegaProjectiveCylinderCurrent_refinement
    (b : TreeN) (J : Word (Child b) → QStar)
    (hJ : OmegaProjectiveCylinderCurrent b J)
    {w : Word (Child b)} (T : OmegaCylinderRefinement b w) :
    omegaCylinderRefinementSum J T = J w := by
  induction T with
  | leaf w => rfl
  | split w children ih =>
    change FinSum.sumC b (fun c => omegaCylinderRefinementSum J (children c)) = J w
    have he : FinSum.sumC b (fun c => omegaCylinderRefinementSum J (children c)) =
        FinSum.sumC b (fun c => J (c :: w)) := by
      apply FinSum.sumC_congr
      intro c
      exact ih c
    rw [he]
    exact hJ w

def omegaBalancedCylinderCharge (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) :
    Word (Child (TreeN.succ b)) → QStar
  | [] => omegaBalancedRootCurrent b z label hl amplitude
  | c :: w => omegaBalancedCylinderCurrent b z label hl amplitude w c

theorem omegaBalancedCylinderCharge_projective (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) :
    OmegaProjectiveCylinderCurrent (TreeN.succ b)
      (omegaBalancedCylinderCharge b z label hl amplitude) := by
  intro w
  cases w with
  | nil => rfl
  | cons c w =>
      exact omegaBalancedCylinderCurrent_children b z label hl amplitude w c

theorem omegaBalancedCylinderCharge_refinement (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    {w : Word (Child (TreeN.succ b))}
    (T : OmegaCylinderRefinement (TreeN.succ b) w) :
    omegaCylinderRefinementSum (omegaBalancedCylinderCharge b z label hl amplitude) T =
      omegaBalancedCylinderCharge b z label hl amplitude w :=
  omegaProjectiveCylinderCurrent_refinement (TreeN.succ b)
    (omegaBalancedCylinderCharge b z label hl amplitude)
    (omegaBalancedCylinderCharge_projective b z label hl amplitude) T

theorem omegaBalancedCylinderCharge_refinement_independent
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    {w : Word (Child (TreeN.succ b))}
    (T U : OmegaCylinderRefinement (TreeN.succ b) w) :
    omegaCylinderRefinementSum (omegaBalancedCylinderCharge b z label hl amplitude) T =
      omegaCylinderRefinementSum (omegaBalancedCylinderCharge b z label hl amplitude) U := by
  rw [omegaBalancedCylinderCharge_refinement, omegaBalancedCylinderCharge_refinement]

theorem omegaBalancedCylinderCharge_root_refinement_zero
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (T : OmegaCylinderRefinement (TreeN.succ b) []) :
    omegaCylinderRefinementSum (omegaBalancedCylinderCharge b z label hl amplitude) T = 𝟘 := by
  rw [omegaBalancedCylinderCharge_refinement]
  exact omegaBalancedRootCurrent_zero b z label hl amplitude hbal

end Rootless
end LocalStar
