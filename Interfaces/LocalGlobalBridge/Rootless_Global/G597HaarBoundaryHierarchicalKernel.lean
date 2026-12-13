import Rootless_Global.G451HaarBlockDtNBridge
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

theorem r164HaarRate_step (q n : TreeN) :
    omegaHaarEnergyRate q (TreeN.succ n) = natCast q * omegaHaarEnergyRate q n := by
  change (natCast q + -𝟙) * (natCast q * omegaWordLevelCount q n) =
    natCast q * ((natCast q + -𝟙) * omegaWordLevelCount q n)
  exact mul_left_comm _ _ _

theorem r164HaarBoundary_distinctBlocks {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (a z : TreeN → QStar)
    (huv : u ≠ v) (ha : FinSum.sumC q (fun c => a c.idx) = 𝟘)
    (hz : FinSum.sumC q (fun c => z c.idx) = 𝟘) :
    omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq (omegaHaarBlockCode u a))
      (omegaCylinderCodePot hq (omegaHaarBlockCode v z)) = 𝟘 := by
  rw [omegaHaarFiniteEnergyPair_block_test hq u a ha,omegaCylinderCodePot_pair,
    omegaHaarBlockCode_pair_distinct hq u v a z huv ha hz,mul_zero]

def r164CommonPrefixContribution (q : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => r164CommonPrefixContribution q n + omegaHaarEnergyRate q n *
      (omegaWordLevelCount q (TreeN.succ n) + -omegaWordLevelCount q n)

def r164PrefixKernelMagnitude (q n : TreeN) : QStar :=
  omegaHaarEnergyRate q n * omegaWordLevelCount q n + -r164CommonPrefixContribution q n

theorem r164PrefixContribution_step_cert :
    polyCheck
      (((PE.var TreeN.zero + -PE.one) * (PE.var TreeN.one * PE.var TreeN.one + -PE.one)) +
        (PE.var TreeN.zero + PE.one) * ((PE.var TreeN.zero + -PE.one) * PE.var TreeN.one *
          (PE.var TreeN.zero * PE.var TreeN.one + -PE.var TreeN.one)))
      ((PE.var TreeN.zero + -PE.one) * ((PE.var TreeN.zero * PE.var TreeN.one) *
        (PE.var TreeN.zero * PE.var TreeN.one) + -PE.one)) = true := by decide +kernel

theorem r164PrefixContribution_closed (q n : TreeN) :
    (natCast q + 𝟙) * r164CommonPrefixContribution q n =
      (natCast q + -𝟙) * (omegaWordLevelCount q n * omegaWordLevelCount q n + -𝟙) := by
  induction n with
  | nil =>
    change (natCast q + 𝟙) * (𝟘 : QStar) = (natCast q + -𝟙) * (𝟙 * 𝟙 + -𝟙)
    rw [mul_zero,one_mul,add_neg_cancel,mul_zero]
  | cons c n ih =>
    cases c
    change (natCast q + 𝟙) * (r164CommonPrefixContribution q n +
      ((natCast q + -𝟙) * omegaWordLevelCount q n) * (natCast q * omegaWordLevelCount q n + -omegaWordLevelCount q n)) =
      (natCast q + -𝟙) * ((natCast q * omegaWordLevelCount q n) * (natCast q * omegaWordLevelCount q n) + -𝟙)
    rw [left_distrib,ih]
    exact polyCheck_sound (lookup [natCast q,omegaWordLevelCount q n]) r164PrefixContribution_step_cert

theorem r164PrefixKernel_cert :
    polyCheck
      ((PE.var TreeN.zero + PE.one) * ((PE.var TreeN.zero + -PE.one) * PE.var TreeN.one * PE.var TreeN.one) +
        -((PE.var TreeN.zero + -PE.one) * (PE.var TreeN.one * PE.var TreeN.one + -PE.one)))
      ((PE.var TreeN.zero + -PE.one) * (PE.var TreeN.zero * (PE.var TreeN.one * PE.var TreeN.one) + PE.one)) = true := by decide +kernel

theorem r164PrefixKernel_closed (q n : TreeN) :
    (natCast q + 𝟙) * r164PrefixKernelMagnitude q n =
      (natCast q + -𝟙) * (natCast q * (omegaWordLevelCount q n * omegaWordLevelCount q n) + 𝟙) := by
  unfold r164PrefixKernelMagnitude omegaHaarEnergyRate
  rw [left_distrib,mul_neg,r164PrefixContribution_closed]
  exact polyCheck_sound (lookup [natCast q,omegaWordLevelCount q n]) r164PrefixKernel_cert

theorem r164SectorFirstCylinderWeight (q : TreeN) :
    omegaSectorCylinderWeight q TreeN.one = inv (natCast q : QStar) := by
  change inv (natCast q * 𝟙 : QStar) = _
  rw [mul_one]

theorem r164SectorFirstCylinderWeight_binary_ternary :
    omegaSectorCylinderWeight (TreeN.succ TreeN.one) TreeN.one ≠
      omegaSectorCylinderWeight (TreeN.succ (TreeN.succ TreeN.one)) TreeN.one := by
  rw [r164SectorFirstCylinderWeight,r164SectorFirstCylinderWeight]
  intro h
  have h2 := congrArg inv h
  rw [inv_inv' (natCast_succ_ne_zero _),
    inv_inv' (natCast_succ_ne_zero _)] at h2
  exact absurd (natCast_injective h2) (by decide)

end Rootless
end LocalStar
