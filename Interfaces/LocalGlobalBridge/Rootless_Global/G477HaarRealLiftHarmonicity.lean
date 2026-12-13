import Rootless_Global.G476HaarRealHarmonicLift
import Rootless_Global.G406RealFiniteNames

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaRealSelectedNodeKirchhoff (U : OmegaNode TreeN.zero → TreeR QStar)
    (v : OmegaNode TreeN.zero) (cs : List TreeN) : Prop :=
  omegaRealEdgeDrop U (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) =
    SComplex.sumRL cs (fun c => omegaRealEdgeDrop U (v,c))

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)

theorem omegaHaarRealLiftMC_edge_converges (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaHaarFiniteLift b root (X.seq n)) e))
      (omegaRealEdgeDrop (omegaHaarRealLiftMC b root hq hp X hX z label hl) e) := by
  rw [omegaHaarRealLiftMC_edge]
  exact omegaGeneralLimitGradient_converges _ _ _ e

theorem omegaHaarRealLiftMC_selectedKirchhoff (v : OmegaNode TreeN.zero) :
    omegaRealSelectedNodeKirchhoff (omegaHaarRealLiftMC b root hq hp X hX z label hl) v
      (omegaSelectedChildIndices (TreeN.succ b)) := by
  let cs := omegaSelectedChildIndices (TreeN.succ b)
  let U := fun n => omegaHaarFiniteLift b root (X.seq n)
  let V := omegaHaarRealLiftMC b root hq hp X hX z label hl
  have hL := omegaHaarRealLiftMC_edge_converges b root hq hp X hX z label hl
    (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  have hR := omegaRealListSum_converges cs
    (fun n c => TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) (v,c)))
    (fun c => omegaRealEdgeDrop V (v,c)) (fun c _ =>
      omegaHaarRealLiftMC_edge_converges b root hq hp X hX z label hl (v,c))
  have he : (fun n => SComplex.sumRL cs (fun c => TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) (v,c)))) =
      fun n => TreeR.ofQ (omegaEdgeDrop TreeN.zero (U n) (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)) := by
    funext n
    rw [SComplex.sumRL_ofQ]
    exact congrArg TreeR.ofQ (omegaHaarFiniteLift_selectedKirchhoff b root v (X.seq n) (hX n) z label hl).symm
  rw [he] at hR
  exact TreeR.limit_unique hL hR

theorem omegaHaarRealLiftMC_side_constant (v : OmegaNode TreeN.zero) (c : TreeN)
    (hc : ¬ TreeN.PathLT c (TreeN.succ (TreeN.succ b))) :
    omegaHaarRealLiftMC b root hq hp X hX z label hl (omegaStep TreeN.zero v c) =
      omegaHaarRealLiftMC b root hq hp X hX z label hl v := by
  have h₁ := omegaHaarRealLiftMC_pointwise b root hq hp X hX z label hl (omegaStep TreeN.zero v c)
  have h₂ := omegaHaarRealLiftMC_pointwise b root hq hp X hX z label hl v
  have he : (fun n => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) (omegaStep TreeN.zero v c))) =
      fun n => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v) := by
    funext n
    exact congrArg TreeR.ofQ (omegaHaarFiniteLift_side_constant b root v (X.seq n) (hX n) z label hl c hc)
  rw [he] at h₁
  exact TreeR.limit_unique h₁ h₂

end

theorem omegaHaarRealLift_selectedKirchhoff (b : TreeN) (root v : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaRealSelectedNodeKirchhoff (omegaHaarRealLift b root hq hp z label hl x) v
      (omegaSelectedChildIndices (TreeN.succ b)) := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_selectedKirchhoff b root hq hp _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl v

theorem omegaHaarRealLift_side_constant (b : TreeN) (root v : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x : Comp (omegaHaarFormNorm _ hq hp)) (c : TreeN) (hc : ¬ TreeN.PathLT c (TreeN.succ (TreeN.succ b))) :
    omegaHaarRealLift b root hq hp z label hl x (omegaStep TreeN.zero v c) =
    omegaHaarRealLift b root hq hp z label hl x v := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_side_constant b root hq hp _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl v c hc

theorem omegaHaarRealLift_finite (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hb : OmegaHaarFiniteBalanced p) :
    omegaHaarRealLift b root hq hp z label hl (Energy.embed (omegaHaarFormNorm _ hq hp) p) =
      fun v => TreeR.ofQ (omegaHaarFiniteLift b root p v) := by
  funext v
  let X := omegaHaarFormBalanceMC hq hp (MC.const (omegaHaarFormNorm _ hq hp) p)
  have h := omegaHaarRealLiftMC_pointwise b root hq hp X (fun n => omegaHaarBalancePot_balanced hq p) z label hl v
  have he : (fun n => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)) =
      fun _ : TreeN => TreeR.ofQ (omegaHaarFiniteLift b root p v) := by
    funext n
    exact congrArg TreeR.ofQ (congrFun (omegaHaarFiniteLift_congr b root (omegaHaarBalancePot_fixed p hb)) v)
  rw [he] at h
  exact TreeR.limit_unique h (omegaRealConverges_constant _)

end Rootless
end LocalStar
