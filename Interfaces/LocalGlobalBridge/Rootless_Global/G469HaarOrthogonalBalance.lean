import Rootless_Global.G468ClosedBalancedHaarBoundary

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy Ground

theorem omegaHaarDetail_pair_detail (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) g =
      omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q g) := by
  refine (congrArg (omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f))
    (omegaCylinderHaar_reconstruct q g)).trans ?_
  rw [omegaCylinderPair_add_right q (TreeN.succ n) (omegaCylinderDetail q f)
    (omegaCylinderLiftOne (omegaCylinderMean q g)) (omegaCylinderDetail q g)]
  have he : omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderLiftOne (omegaCylinderMean q g)) = 𝟘 :=
    (omegaCylinderPair_comm q (TreeN.succ n) (omegaCylinderDetail q f) _).trans
      (omegaCylinderDetail_orthogonal q n hq f (omegaCylinderMean q g))
  rw [he,zero_add]

theorem omegaHaarBalanceFn_level_symmetric (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderPair q n (omegaHaarBalanceFn f) g = omegaCylinderPair q n f (omegaHaarBalanceFn g) := by
  cases n with
  | nil => rfl
  | cons c n =>
    cases c
    change omegaCylinderPair q (TreeN.succ n) (omegaHaarBalanceFn f) g = omegaCylinderPair q (TreeN.succ n) f (omegaHaarBalanceFn g)
    refine (omegaCylinderPair_eq_of_level q (TreeN.succ n) (omegaHaarBalanceFn f) g (omegaCylinderDetail q f) g
      (omegaHaarBalanceFn_pos_eq f) (fun _ _ => rfl)).trans ?_
    refine (omegaHaarDetail_pair_detail q n hq f g).trans ?_
    refine (omegaCylinderPair_comm q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q g)).trans ?_
    refine (omegaHaarDetail_pair_detail q n hq g f).symm.trans ?_
    refine (omegaCylinderPair_comm q (TreeN.succ n) (omegaCylinderDetail q g) f).trans ?_
    exact (omegaCylinderPair_eq_of_level q (TreeN.succ n) f (omegaHaarBalanceFn g) f (omegaCylinderDetail q g)
      (fun _ _ => rfl) (omegaHaarBalanceFn_pos_eq g)).symm

theorem omegaHaarBallPair_balance_symmetric (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaHaarBallPair q n (omegaHaarBalanceFn f) g = omegaHaarBallPair q n f (omegaHaarBalanceFn g) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change omegaHaarBallPair q (TreeN.succ n) (omegaHaarBalanceFn f) g = omegaHaarBallPair q (TreeN.succ n) f (omegaHaarBalanceFn g)
    rw [omegaHaarBallPair_step q n (omegaHaarBalanceFn f) g,omegaHaarBallPair_step q n f (omegaHaarBalanceFn g),
      ih,omegaHaarBalanceFn_level_symmetric q (TreeN.succ n) hq f g]

theorem omegaHaarBalancePot_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p r : FinPot q) :
    omegaHaarWeightedPair (omegaHaarBalancePot p) r = omegaHaarWeightedPair p (omegaHaarBalancePot r) := by
  have hv : VanishFrom (omegaHaarBalancePot p).fn (TreeN.succ p.dep) := omegaHaarBalanceFn_vanish p.fn p.vanishFrom
  rw [omegaHaarWeightedPair_on (omegaHaarBalancePot p) r hv,omegaHaarWeightedPair_on p (omegaHaarBalancePot r) p.vanishFrom]
  exact omegaHaarBallPair_balance_symmetric q p.dep hq p.fn r.fn

theorem omegaHaarBalanceProjection_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) : cpair (omegaHaarBalanceProjection hq x) y = cpair x (omegaHaarBalanceProjection hq y) := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      change TreeR.mkR (MC.pairCSeq (omegaHaarBalanceMC hq X) Y) = TreeR.mkR (MC.pairCSeq X (omegaHaarBalanceMC hq Y))
      apply TreeR.mkR_sound
      exact TOField.seqEquiv_of_eq (fun n => omegaHaarBalancePot_symmetric hq (X.seq n) (Y.seq n))

theorem omegaHaarBalanceProjection_residual_orthogonal {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) (hy : OmegaHaarTrackedBoundary q hq y) :
    cpair (Comp.sub x (omegaHaarBalanceProjection hq x)) y = 𝟘 := by
  have he : cpair (omegaHaarBalanceProjection hq x) y = cpair x y :=
    (omegaHaarBalanceProjection_symmetric hq x y).trans
      (congrArg (fun z : OmegaHaarCompletion q hq => cpair x z) (omegaHaarBalanceProjection_fixed hq y hy))
  change cpair (Comp.add x (Comp.neg (omegaHaarBalanceProjection hq x))) y = 𝟘
  refine (cpair_add_left x (Comp.neg (omegaHaarBalanceProjection hq x)) y).trans ?_
  rw [cpair_neg_left (omegaHaarBalanceProjection hq x) y,he,add_neg_cancel]

theorem omegaHaarBalanceProjection_residual_orthogonal_image {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (x y : OmegaHaarCompletion q hq) :
    cpair (Comp.sub x (omegaHaarBalanceProjection hq x)) (omegaHaarBalanceProjection hq y) = 𝟘 :=
  omegaHaarBalanceProjection_residual_orthogonal hq x _ (omegaHaarBalanceProjection_balanced hq y)

end Rootless
end LocalStar
