import Rootless_Global.G486HaarRealLiftAdditive
import Rootless_Global.G379RealFiniteProbePolarization

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealHalf_two_mul (a : TreeR QStar) : TreeR.ofQ omegaHalfQ * (omegaRealTwo * a) = a := by
  have he : TreeR.ofQ omegaHalfQ * omegaRealTwo = 𝟙 := by
    have ht : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by
      rw [TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl
    rw [ht,← TreeR.ofQ_mul,omegaHalfQ_double 𝟙,TreeR.ofQ_one]
  rw [← mul_assoc,he,one_mul]

theorem omegaRealPrimitiveCross_polarize (F : List (OmegaOrientedEdge TreeN.zero))
    (U V : OmegaNode TreeN.zero → TreeR QStar) :
    TreeR.ofQ omegaHalfQ * ((omegaRealEnergyOn (fun v => U v + V v) F + -omegaRealEnergyOn U F) + -omegaRealEnergyOn V F) =
      omegaRealPrimitiveCross F U V := by
  rw [omegaRealEnergyOn_polarize]
  rw [add_right_comm (omegaRealEnergyOn U F + omegaRealEnergyOn V F) _ (-omegaRealEnergyOn U F),
    add_right_comm (omegaRealEnergyOn U F) (omegaRealEnergyOn V F) (-omegaRealEnergyOn U F),add_neg_cancel,zero_add,
    add_right_comm (omegaRealEnergyOn V F) _ (-omegaRealEnergyOn V F),add_neg_cancel,zero_add,omegaRealHalf_two_mul]

theorem omegaHaarFormEnergyPair_polarize {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : Comp (omegaHaarFormNorm q hq hp)) :
    TreeR.ofQ omegaHalfQ * ((omegaHaarFormEnergyValue hq hp (Comp.add x y) + -omegaHaarFormEnergyValue hq hp x) +
      -omegaHaarFormEnergyValue hq hp y) = omegaHaarFormEnergyPairValue hq hp x y := by
  change TreeR.ofQ omegaHalfQ * ((omegaHaarFormEnergyPairValue hq hp (Comp.add x y) (Comp.add x y) +
    -omegaHaarFormEnergyPairValue hq hp x x) + -omegaHaarFormEnergyPairValue hq hp y y) = _
  rw [omegaHaarFormEnergyPair_add_left,omegaHaarFormEnergyPair_add_right hq hp x x y,
    omegaHaarFormEnergyPair_add_right hq hp y x y,omegaHaarFormEnergyPair_comm hq hp y x]
  let a := omegaHaarFormEnergyPairValue hq hp x x
  let b := omegaHaarFormEnergyPairValue hq hp y y
  let c := omegaHaarFormEnergyPairValue hq hp x y
  change TreeR.ofQ omegaHalfQ * (((a+c)+(c+b)+ -a)+ -b) = c
  have he : ((a+c)+(c+b)+ -a)+ -b = c+c := by
    rw [add_comm c b,add_add_add_comm a c b c,add_right_comm (a+b) (c+c) (-a),
      add_right_comm a b (-a),add_neg_cancel,zero_add,add_right_comm b (c+c) (-b),add_neg_cancel,zero_add]
  have hd : omegaRealTwo * c = c+c := by
    unfold omegaRealTwo
    rw [right_distrib,one_mul]
  rw [he,← hd,omegaRealHalf_two_mul]

theorem omegaHaarRealLift_cutCross_converges (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x y : Comp (omegaHaarFormNorm _ hq hp)) :
    TreeR.ConvergesTo (fun H => omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) H)
      (omegaHaarRealLift b root hq hp z label hl x) (omegaHaarRealLift b root hq hp z label hl y))
      (omegaHaarFormEnergyPairValue hq hp (omegaHaarFormBalanceProjection hq hp x) (omegaHaarFormBalanceProjection hq hp y)) := by
  have hs := omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl (Comp.add x y)
  have hx := omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl x
  have hy := omegaHaarRealLift_cutEnergy_converges b root hq hp z label hl y
  rw [omegaHaarRealLift_add,omegaHaarFormBalanceProjection_add] at hs
  have h := TreeR.converges_mul (omegaRealConverges_constant (TreeR.ofQ omegaHalfQ))
    (TreeR.converges_add (TreeR.converges_add hs (TreeR.converges_neg hx)) (TreeR.converges_neg hy))
  let U := omegaHaarRealLift b root hq hp z label hl x
  let V := omegaHaarRealLift b root hq hp z label hl y
  let F := omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b))
  have he : (fun H => TreeR.ofQ omegaHalfQ * ((omegaRealEnergyOn (fun v => U v + V v) (F H) + -omegaRealEnergyOn U (F H)) + -omegaRealEnergyOn V (F H))) =
      fun H => omegaRealPrimitiveCross (F H) U V := funext (fun H => omegaRealPrimitiveCross_polarize (F H) U V)
  rw [he,omegaHaarFormEnergyPair_polarize] at h
  exact h

theorem omegaHaarRealLift_cutCross_operator (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (a c : Comp (omegaHaarFormNorm _ hq hp)) (y : OmegaHaarCompletion _ hq)
    (ha : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp a))
    (hc : OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp c))
    (h : OmegaHaarTrackedOperatorGraph hq (omegaHaarFormEmbed hq hp a) y) :
    TreeR.ConvergesTo (fun H => omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) H)
      (omegaHaarRealLift b root hq hp z label hl a) (omegaHaarRealLift b root hq hp z label hl c))
      (cpair y (omegaHaarFormEmbed hq hp c)) := by
  have hfix : ∀ x : Comp (omegaHaarFormNorm _ hq hp), OmegaHaarTrackedBoundary _ hq (omegaHaarFormEmbed hq hp x) → omegaHaarFormBalanceProjection hq hp x = x := by
    intro x hx
    apply omegaHaarFormEmbed_injective hq hp
    rw [omegaHaarFormBalanceProjection_embed,omegaHaarBalanceProjection_fixed hq _ hx]
  have hs := omegaHaarRealLift_cutCross_converges b root hq hp z label hl a c
  rw [hfix a ha,hfix c hc,omegaHaarFormEnergyPair_operator hq hp _ y h a c rfl] at hs
  exact hs

end Rootless
end LocalStar
