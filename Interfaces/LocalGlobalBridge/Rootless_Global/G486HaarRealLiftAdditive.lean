import Rootless_Global.G483HaarRealLiftCutLimit

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarRealLift_add (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (x y : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaHaarRealLift b root hq hp z label hl (Comp.add x y) =
      fun v => omegaHaarRealLift b root hq hp z label hl x v + omegaHaarRealLift b root hq hp z label hl y v := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      funext v
      let A := omegaHaarFormBalanceMC hq hp X
      let B := omegaHaarFormBalanceMC hq hp Y
      let C := omegaHaarFormBalanceMC hq hp (MC.add X Y)
      have hA : ∀ n, OmegaHaarFiniteBalanced (A.seq n) := fun n => omegaHaarBalancePot_balanced hq (X.seq n)
      have hB : ∀ n, OmegaHaarFiniteBalanced (B.seq n) := fun n => omegaHaarBalancePot_balanced hq (Y.seq n)
      have hC : ∀ n, OmegaHaarFiniteBalanced (C.seq n) := fun n => omegaHaarBalancePot_balanced hq ((MC.add X Y).seq n)
      change omegaHaarRealLiftMC b root hq hp C hC z label hl v =
        omegaHaarRealLiftMC b root hq hp A hA z label hl v + omegaHaarRealLiftMC b root hq hp B hB z label hl v
      have h := omegaHaarRealLiftMC_pointwise b root hq hp C hC z label hl v
      have he : (fun n => TreeR.ofQ (omegaHaarFiniteLift b root (C.seq n) v)) =
          fun n => TreeR.ofQ (omegaHaarFiniteLift b root (A.seq n) v) + TreeR.ofQ (omegaHaarFiniteLift b root (B.seq n) v) := by
        funext n
        have hc : FinPot.Eqv (C.seq n) ((A.seq n).add (B.seq n)) := omegaHaarBalancePot_add (X.seq n) (Y.seq n)
        rw [omegaHaarFiniteLift_congr b root hc,omegaHaarFiniteLift_add,TreeR.ofQ_add]
      rw [he] at h
      exact TreeR.limit_unique h (TreeR.converges_add
        (omegaHaarRealLiftMC_pointwise b root hq hp A hA z label hl v)
        (omegaHaarRealLiftMC_pointwise b root hq hp B hB z label hl v))

theorem omegaHaarFormBalanceProjection_add {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : Comp (omegaHaarFormNorm q hq hp)) :
    omegaHaarFormBalanceProjection hq hp (Comp.add x y) = Comp.add (omegaHaarFormBalanceProjection hq hp x) (omegaHaarFormBalanceProjection hq hp y) := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      change cls (omegaHaarFormBalanceMC hq hp (MC.add X Y)) = cls (MC.add (omegaHaarFormBalanceMC hq hp X) (omegaHaarFormBalanceMC hq hp Y))
      exact omegaCompletion_cls_eq_of_pointwise_eqv _ _ (fun n => omegaHaarBalancePot_add (X.seq n) (Y.seq n))

theorem omegaHaarFormEnergyPair_add_left {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y z : Comp (omegaHaarFormNorm q hq hp)) :
    omegaHaarFormEnergyPairValue hq hp (Comp.add x y) z = omegaHaarFormEnergyPairValue hq hp x z + omegaHaarFormEnergyPairValue hq hp y z := by
  unfold omegaHaarFormEnergyPairValue
  rw [Energy.transfer_add,Energy.cpair_add_left]

theorem omegaHaarFormEnergyPair_comm {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y : Comp (omegaHaarFormNorm q hq hp)) :
    omegaHaarFormEnergyPairValue hq hp x y = omegaHaarFormEnergyPairValue hq hp y x :=
  Energy.cpair_comm _ _

theorem omegaHaarFormEnergyPair_add_right {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (x y z : Comp (omegaHaarFormNorm q hq hp)) :
    omegaHaarFormEnergyPairValue hq hp x (Comp.add y z) = omegaHaarFormEnergyPairValue hq hp x y + omegaHaarFormEnergyPairValue hq hp x z := by
  rw [omegaHaarFormEnergyPair_comm hq hp x (Comp.add y z),omegaHaarFormEnergyPair_add_left,
    omegaHaarFormEnergyPair_comm hq hp y x,omegaHaarFormEnergyPair_comm hq hp z x]

end Rootless
end LocalStar
