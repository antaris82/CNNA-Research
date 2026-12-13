import Rootless_Global.G456HaarCommonCutConvergence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarLiftCutDtNEnergy (b : TreeN) (root anchor : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (N : TreeN) : TreeR QStar :=
  TreeR.ofQ (omegaCutFiniteDtNEnergy anchor (omegaHaarFiniteLift b root p)
    (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N))

theorem omegaHaarLiftCutDtNEnergy_converges (b : TreeN) (root anchor : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b))) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    TreeR.ConvergesTo (omegaHaarLiftCutDtNEnergy b root anchor p) (TreeR.ofQ (omegaHaarFiniteEnergyPair p p)) := by
  have he : omegaHaarLiftCutDtNEnergy b root anchor p = fun N => TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaHaarFiniteLift b root p)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N)) := by
    funext N
    unfold omegaHaarLiftCutDtNEnergy
    rw [omegaCutFiniteDtNEnergy_exact anchor _ _ (omegaSectorEdgeCut_nodup _ _ _ _)]
  rw [he]
  exact omegaHaarLiftCutEnergy_converges b root anchor p hp hq z label hl

theorem omegaHaarFiniteEnergyPair_polarize {q : TreeN} (p r : FinPot q) :
    omegaHalfQ * ((omegaHaarFiniteEnergyPair (p.add r) (p.add r) + -omegaHaarFiniteEnergyPair p p) +
      -omegaHaarFiniteEnergyPair r r) = omegaHaarFiniteEnergyPair p r := by
  rw [omegaHaarFiniteEnergyPair_add_left p r (p.add r),omegaHaarFiniteEnergyPair_add_right p p r,
    omegaHaarFiniteEnergyPair_add_right r p r,omegaHaarFiniteEnergyPair_comm r p]
  let a := omegaHaarFiniteEnergyPair p p
  let b := omegaHaarFiniteEnergyPair r r
  let c := omegaHaarFiniteEnergyPair p r
  have he : ((a+c)+(c+b)+ -a)+ -b = c+c := by
    rw [add_comm c b,add_add_add_comm a c b c,add_right_comm (a+b) (c+c) (-a),
      add_right_comm a b (-a),add_neg_cancel,zero_add,add_right_comm b (c+c) (-b),add_neg_cancel,zero_add]
  change omegaHalfQ * (((a+c)+(c+b)+ -a)+ -b) = c
  rw [he,omegaHalfQ_double]

theorem omegaCutFiniteDtNCross_half_polarization (anchor : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaHalfQ * ((omegaCutFiniteDtNEnergy anchor (fun v => U v + V v) F + -omegaCutFiniteDtNEnergy anchor U F) +
      -omegaCutFiniteDtNEnergy anchor V F) = omegaCutFiniteDtNCross anchor U V F := by
  rw [omegaCutFiniteDtN_polarization anchor U V F hF]
  let a := omegaCutFiniteDtNEnergy anchor U F
  let b := omegaCutFiniteDtNEnergy anchor V F
  let c := omegaCutFiniteDtNCross anchor U V F
  have he : (((a+b)+(c+c))+ -a)+ -b = c+c := by
    rw [add_right_comm (a+b) (c+c) (-a),add_right_comm a b (-a),add_neg_cancel,zero_add,
      add_right_comm b (c+c) (-b),add_neg_cancel,zero_add]
  change omegaHalfQ * ((((a+b)+(c+c))+ -a)+ -b) = c
  rw [he,omegaHalfQ_double]

def omegaHaarLiftCutDtNCross (b : TreeN) (root anchor : OmegaNode TreeN.zero)
    (p r : FinPot (TreeN.succ (TreeN.succ b))) (N : TreeN) : TreeR QStar :=
  TreeR.ofQ (omegaCutFiniteDtNCross anchor (omegaHaarFiniteLift b root p) (omegaHaarFiniteLift b root r)
    (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) N))

theorem omegaHaarLiftCutDtNCross_converges (b : TreeN) (root anchor : OmegaNode TreeN.zero)
    (p r : FinPot (TreeN.succ (TreeN.succ b))) (hp : OmegaHaarFiniteBalanced p) (hr : OmegaHaarFiniteBalanced r)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b))) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    TreeR.ConvergesTo (omegaHaarLiftCutDtNCross b root anchor p r) (TreeR.ofQ (omegaHaarFiniteEnergyPair p r)) := by
  have hsum := omegaHaarLiftCutDtNEnergy_converges b root anchor (p.add r) (omegaHaarFiniteBalanced_add p r hp hr) hq z label hl
  have hP := omegaHaarLiftCutDtNEnergy_converges b root anchor p hp hq z label hl
  have hR := omegaHaarLiftCutDtNEnergy_converges b root anchor r hr hq z label hl
  have h := TreeR.converges_mul (omegaRealConverges_constant (TreeR.ofQ omegaHalfQ))
    (TreeR.converges_add (TreeR.converges_add hsum (TreeR.converges_neg hP)) (TreeR.converges_neg hR))
  have hf : (fun N => TreeR.ofQ omegaHalfQ * ((omegaHaarLiftCutDtNEnergy b root anchor (p.add r) N +
      -omegaHaarLiftCutDtNEnergy b root anchor p N) + -omegaHaarLiftCutDtNEnergy b root anchor r N)) =
      omegaHaarLiftCutDtNCross b root anchor p r := by
    funext N
    unfold omegaHaarLiftCutDtNEnergy omegaHaarLiftCutDtNCross
    rw [omegaHaarFiniteLift_add b root p r,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul,
      omegaCutFiniteDtNCross_half_polarization anchor _ _ _ (omegaSectorEdgeCut_nodup _ _ _ _)]
  have he : TreeR.ofQ omegaHalfQ * ((TreeR.ofQ (omegaHaarFiniteEnergyPair (p.add r) (p.add r)) +
      -TreeR.ofQ (omegaHaarFiniteEnergyPair p p)) + -TreeR.ofQ (omegaHaarFiniteEnergyPair r r)) =
      TreeR.ofQ (omegaHaarFiniteEnergyPair p r) := by
    rw [← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul,omegaHaarFiniteEnergyPair_polarize]
  rw [hf,he] at h
  exact h

end Rootless
end LocalStar
