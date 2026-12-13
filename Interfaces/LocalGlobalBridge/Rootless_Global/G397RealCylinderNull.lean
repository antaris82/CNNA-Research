import Rootless_Global.G391SelectedMeanSquareNull
import Rootless_Global.G378RealSelectedIntrinsicClosure
import Rootless_Global.G381RealEnergyPerturbation
import Rootless_Global.G376CylinderHaarRefinement

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaRealCylinderPair (q n : TreeN) (f g : Word (Child q) → TreeR QStar) : TreeR QStar :=
  TreeR.ofQ (omegaSectorCylinderWeight q n) * SComplex.sumRL (omegaSectorWords q n) (fun w => f w * g w)

theorem omegaRealCylinderPair_ofQ (q n : TreeN) (f g : Word (Child q) → QStar) :
    omegaRealCylinderPair q n (fun w => TreeR.ofQ (f w)) (fun w => TreeR.ofQ (g w)) =
      TreeR.ofQ (omegaCylinderPair q n f g) := by
  unfold omegaRealCylinderPair omegaCylinderPair
  have he : (fun w => TreeR.ofQ (f w) * TreeR.ofQ (g w)) =
      (fun w => TreeR.ofQ (f w * g w)) := by
    funext w
    exact (TreeR.ofQ_mul (f w) (g w)).symm
  rw [he, SComplex.sumRL_ofQ, omegaSectorWords_sum, TreeR.ofQ_mul]

theorem omegaRealCylinderPair_nonneg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → TreeR QStar) : 𝟘 ≤ omegaRealCylinderPair q n f f := by
  unfold omegaRealCylinderPair
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (omegaSectorCylinderWeight_nonneg q hq n))
    (SComplex.sumRL_nonneg (omegaSectorWords q n) (fun w _ => omegaReal_square_nonneg (f w)))
  rw [mul_zero] at h
  exact h

theorem omegaRealCylinderPair_square_bound (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → TreeR QStar) (r : QStar)
    (h : ∀ w, InL w (omegaSectorWords q n) → f w * f w ≤ TreeR.ofQ r) :
    omegaRealCylinderPair q n f f ≤ TreeR.ofQ r := by
  unfold omegaRealCylinderPair
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (omegaSectorCylinderWeight_nonneg q hq n))
    (SComplex.sumRL_le (g := fun _ => TreeR.ofQ r) (omegaSectorWords q n) h)
  rw [SComplex.sumRL_ofQ (fun _ => r), omegaSectorWords_sum, omegaWordLevelSum_const,
    ← TreeR.ofQ_mul] at hh
  unfold omegaSectorCylinderWeight at hh
  rw [← mul_assoc, inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)), one_mul] at hh
  exact hh

def OmegaSelectedRealMeanSquareNull (root : OmegaNode TreeN.zero) (q : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ N : TreeN, ∀ n, TreeN.PathLE N n →
    omegaRealCylinderPair q n (fun w => U (omegaSelectedWordNode TreeN.zero root w))
      (fun w => U (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (eps (K := QStar) k)

theorem omegaSelectedRealUniform_meanSquareNull (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : ∀ k : TreeN, ∃ S : List (OmegaNode TreeN.zero),
      (∀ v, InL v S → OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) ∧
      ∀ v, OmegaSelectedDescendant root (omegaSelectedChildIndices b) v →
        ¬ InL v S → TreeR.RClose (U v) 𝟘 (eps k)) :
    OmegaSelectedRealMeanSquareNull root (TreeN.succ b) U := by
  intro k
  obtain ⟨S,_,hsmall⟩ := hU (TreeN.succ k)
  let N := omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) S
  refine ⟨N,?_⟩
  intro n hn
  apply omegaRealCylinderPair_square_bound (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b))
  intro w hw
  let v := omegaSelectedWordNode TreeN.zero root w
  have hout : ¬ InL v S := by
    intro hs
    have hd : TreeN.PathLE N (Word.depth w) := by
      rw [omegaSectorWords_depth _ _ _ hw]
      exact hn
    exact omegaRegularSectorNode_avoids_after root v (TreeN.succ b) S hs w hd rfl
  have hc := hsmall v (omegaRegularSectorNode_selected root b w) hout
  have he := omegaRealClose_residual_square (U v) 𝟘 k hc
  rw [neg_zero, add_zero] at he
  exact TreeR.le_trans he (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_add k k)))

theorem omegaSelectedRealIntrinsic_meanSquareNull (root : OmegaNode TreeN.zero) (b : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaSelectedRealIntrinsic root (omegaSelectedChildIndices b) U) :
    OmegaSelectedRealMeanSquareNull root (TreeN.succ b) U :=
  omegaSelectedRealUniform_meanSquareNull root b U hU.2.2.1

end Rootless
end LocalStar
