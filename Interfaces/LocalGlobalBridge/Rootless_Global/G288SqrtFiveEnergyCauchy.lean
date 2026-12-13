import Rootless_Global.G287SqrtFiveRationalApproximation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaOneEdgeUnit_energy_one (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaEnergyBound TreeN.zero (omegaOneEdgeUnit v c) 𝟙 := by
  have h := omegaSiblingFinitePotential_energyBound v [c]
    (omegaOneEdgeUnit_nodup c) (fun _ => (𝟙 : QStar)) 𝟘
  change omegaEnergyBound TreeN.zero (omegaOneEdgeUnit v c)
    ((𝟘 + -𝟙) * (𝟘 + -𝟙) + 𝟘) at h
  rw [zero_add, neg_mul_neg, one_mul, add_zero] at h
  exact h

theorem omegaSqrtFiveRationalStage_energyCauchy (v : OmegaNode TreeN.zero)
    (c : TreeN) :
    OmegaGeneralEnergyCauchy (omegaSqrtFiveRationalStage v c) TreeN.succ := by
  intro k n m hn hm
  let d := omegaSqrtFiveSeq n + -omegaSqrtFiveSeq m
  have hd : abs d ≤ eps (K := QStar) k :=
    omegaSqrtFiveCSeq.isMod k n m hn hm
  have hd1 : abs d ≤ (𝟙 : QStar) := le_trans hd (eps_le_one k)
  have habs : abs d * abs d ≤ eps (K := QStar) k := by
    have h := mul_le_mul_of_nonneg_left (abs_nonneg d) hd1
    rw [mul_one] at h
    exact le_trans h hd
  have hsq : d * d ≤ eps (K := QStar) k := by
    rw [← abs_mul, abs_of_zero_le (mul_self_nonneg d)] at habs
    exact habs
  have hf : (fun w => omegaSqrtFiveRationalStage v c n w +
      -omegaSqrtFiveRationalStage v c m w) =
      omegaScale TreeN.zero d (omegaOneEdgeUnit v c) := by
    funext w
    change omegaSqrtFiveSeq n * omegaOneEdgeUnit v c w +
      -(omegaSqrtFiveSeq m * omegaOneEdgeUnit v c w) =
      (omegaSqrtFiveSeq n + -omegaSqrtFiveSeq m) * omegaOneEdgeUnit v c w
    rw [right_distrib, neg_mul]
  rw [hf]
  have hb := omegaEnergyBound_scale TreeN.zero d (omegaOneEdgeUnit v c) 𝟙
    (omegaOneEdgeUnit_energy_one v c)
  rw [mul_one] at hb
  intro F hF
  exact le_trans (hb F hF) hsq

theorem omegaSqrtFiveRationalStage_unconditional_limit
    (v w : OmegaNode TreeN.zero) (c : TreeN) :
    omegaGeneralLimitPotential (omegaSqrtFiveRationalStage v c) TreeN.succ
      (omegaSqrtFiveRationalStage_energyCauchy v c) v w =
      (omegaSqrtFiveEdge v c).potential w :=
  omegaSqrtFiveRationalStage_limit_identified v w c TreeN.succ
    (omegaSqrtFiveRationalStage_energyCauchy v c)

theorem omegaSqrtFiveRationalStage_strong (v : OmegaNode TreeN.zero)
    (c : TreeN) :
    OmegaGeneralStrongPrimitiveLimitMod (omegaSqrtFiveRationalStage v c)
      TreeN.succ (omegaSqrtFiveRationalStage_energyCauchy v c) :=
  omegaGeneral_strongPrimitiveLimitMod (omegaSqrtFiveRationalStage v c)
    TreeN.succ (omegaSqrtFiveRationalStage_energyCauchy v c)

theorem omegaSqrtFiveRationalStage_pinned_limit
    (v : OmegaNode TreeN.zero) (c N : TreeN)
    (hN : TreeN.PathLE (TreeN.succ TreeN.zero) N) :
    omegaGeneralLimitPinned (omegaSqrtFiveRationalStage v c) TreeN.succ
      (omegaSqrtFiveRationalStage_energyCauchy v c) N hN
      (omegaSqrtFiveRationalStage_bounded v c N) v = omegaSqrtFiveEdge v c := by
  cases h : omegaGeneralLimitPinned (omegaSqrtFiveRationalStage v c) TreeN.succ
      (omegaSqrtFiveRationalStage_energyCauchy v c) N hN
      (omegaSqrtFiveRationalStage_bounded v c N) v with
  | mk f hf he =>
    cases h' : omegaSqrtFiveEdge v c with
    | mk g hg hge =>
      have hfg : f = g := by
        funext w
        have ht := omegaSqrtFiveRationalStage_unconditional_limit v w c
        change (omegaGeneralLimitPinned (omegaSqrtFiveRationalStage v c) TreeN.succ
          (omegaSqrtFiveRationalStage_energyCauchy v c) N hN
          (omegaSqrtFiveRationalStage_bounded v c N) v).potential w =
          (omegaSqrtFiveEdge v c).potential w at ht
        rw [h, h'] at ht
        exact ht
      cases hfg
      rfl

end Rootless
end LocalStar
