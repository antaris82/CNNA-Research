import Rootless_Global.G684HaarPBFiniteOperator
import Rootless_Global.G694HaarGeneralSpectralMultiplier
import Rootless_Global.G602HaarActualPrefixKernel
import Rootless_Global.G690HaarSpectralCounting

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

def r182GreenFactor (q : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => omegaSectorCylinderWeight q n

def r182ScaledGreenPot {q : TreeN} (p : FinPot q) : FinPot q :=
  omegaHaarLevelMultiplier (r182GreenFactor q) p

theorem r182ScaledGreen_inverse {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (p : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot (r182ScaledGreenPot p)) ((r181MeanFreePot p).smul (natCast q + -𝟙)) := by
  intro w
  cases w with
  | nil => change (𝟘 : QStar) * (𝟘 * p.fn []) = (natCast q + -𝟙) * 𝟘; rw [zero_mul,mul_zero]
  | cons c u =>
    change ((natCast q + -𝟙)*omegaWordLevelCount q (Word.depth u)) *
      (inv (omegaWordLevelCount q (Word.depth u))*p.fn (c::u)) = (natCast q + -𝟙)*p.fn (c::u)
    rw [mul_assoc,← mul_assoc (omegaWordLevelCount q (Word.depth u)),TField.mul_inv_cancel' (ne_zero_of_pos (omegaCylinderLevelCount_pos q _ hq)),one_mul]

def r182GreenDensity (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN)
    (a b : Word (Child q)) : QStar :=
  r182MultiplierCylinderPair (r182GreenFactor q) q hq n (r165CylinderDensity q n a) (r165CylinderDensity q n b)

theorem r182GreenDensity_base (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) :
    r182GreenDensity q hq TreeN.zero a b = 𝟘 := by
  unfold r182GreenDensity
  rw [r182MultiplierCylinderPair_base]
  exact zero_mul _

theorem r182GreenDensity_step (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (c d : Child q) (a b : Word (Child q)) (ha : Word.depth a = n) :
    r182GreenDensity q hq (TreeN.succ n) (c :: a) (d :: b) =
      r182GreenDensity q hq n a b + omegaSectorCylinderWeight q n *
        ((if c :: a = d :: b then omegaWordLevelCount q (TreeN.succ n) else 𝟘) +
          -(if a = b then omegaWordLevelCount q n else 𝟘)) := by
  let f := r165CylinderDensity q (TreeN.succ n) (c :: a)
  let g := r165CylinderDensity q (TreeN.succ n) (d :: b)
  have hs := omegaCylinderLevelHaar_pair_split q n hq f g
  have hd : omegaCylinderLevelPair q (TreeN.succ n) (omegaCylinderLevelDetail q n f) (omegaCylinderLevelDetail q n g) =
      omegaCylinderLevelPair q (TreeN.succ n) f g +
        -omegaCylinderLevelPair q n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g) := by
    rw [hs,add_comm (omegaCylinderLevelPair q n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g)) _,
      add_assoc,add_neg_cancel,add_zero]
  have hm : omegaCylinderLevelMean q n f = r165CylinderDensity q n a := r165CylinderDensity_mean q n hq c a
  have hn : omegaCylinderLevelMean q n g = r165CylinderDensity q n b := r165CylinderDensity_mean q n hq d b
  change r182MultiplierCylinderPair (r182GreenFactor q) q hq (TreeN.succ n) f g = _
  rw [r182MultiplierCylinderPair_step (r182GreenFactor q) q n hq f g,hd,hm,hn]
  change r182GreenDensity q hq n a b + omegaSectorCylinderWeight q n *
    (omegaCylinderLevelPair q (TreeN.succ n) (r165CylinderDensity q (TreeN.succ n) (c::a))
      (r165CylinderDensity q (TreeN.succ n) (d::b)) +
      -omegaCylinderLevelPair q n (r165CylinderDensity q n a) (r165CylinderDensity q n b)) = _
  rw [r165CylinderDensity_pair q (TreeN.succ n) hq (c::a) (d::b) (congrArg TreeN.succ ha),
    r165CylinderDensity_pair q n hq a b ha]

end Rootless
end LocalStar
