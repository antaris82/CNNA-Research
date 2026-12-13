import Rootless_Global.G683HaarPBRateComparison
import Rootless_Global.G602HaarActualPrefixKernel

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r181PBScaledWordRate (q : TreeN) : Word (Child q) → QStar
  | [] => 𝟘
  | _::u => r181PBScaledRate q (Word.depth u)

def r181MeanFreePot {q : TreeN} (p : FinPot q) : FinPot q where
  fn := fun w => match w with
    | [] => 𝟘
    | _::_ => p.fn w
  supp := p.supp
  vanish := fun w hw => by
    cases w with
    | nil => rfl
    | cons c u => exact p.vanish (c::u) hw

def r181PBScaledPot {q : TreeN} (p : FinPot q) : FinPot q where
  fn := fun w => r181PBScaledWordRate q w * p.fn w
  supp := p.supp
  vanish := fun w hw => by rw [p.vanish w hw,mul_zero]

theorem r181PBScaledPot_affine {q : TreeN} (p : FinPot q) :
    FinPot.Eqv ((r181PBScaledPot p).smul (natCast q + -𝟙))
      (((omegaHaarSpectralPot p).smul ((𝟙+𝟙)*(natCast q+𝟙))).sub
        ((r181MeanFreePot p).smul ((𝟙+𝟙)*(natCast q + -𝟙)))) := by
  intro w
  cases w with
  | nil =>
    change (natCast q + -𝟙)*(𝟘*p.fn []) = ((𝟙+𝟙)*(natCast q+𝟙))*(𝟘*p.fn []) +
      -(((𝟙+𝟙)*(natCast q + -𝟙))*𝟘)
    simp only [zero_mul,mul_zero,neg_zero,add_zero]
  | cons c u =>
    change (natCast q + -𝟙)*(r181PBScaledRate q (Word.depth u)*p.fn (c::u)) =
      ((𝟙+𝟙)*(natCast q+𝟙))*(omegaHaarEnergyRate q (Word.depth u)*p.fn (c::u)) +
        -(((𝟙+𝟙)*(natCast q + -𝟙))*p.fn (c::u))
    rw [← mul_assoc (natCast q + -𝟙) (r181PBScaledRate q (Word.depth u)),
      ← mul_assoc ((𝟙+𝟙)*(natCast q+𝟙)) (omegaHaarEnergyRate q (Word.depth u)),
      r181PBScaledRate_affine,right_distrib,neg_mul]

theorem r181PBScaledPot_block {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (A : TreeN → QStar) (hA : FinSum.sumC q (fun c => A c.idx) = 𝟘) :
    FinPot.Eqv (r181PBScaledPot (omegaCylinderCodePot hq (omegaHaarBlockCode u A)))
      ((omegaCylinderCodePot hq (omegaHaarBlockCode u A)).smul (r181PBScaledRate q (Word.depth u))) := by
  intro w
  change r181PBScaledWordRate q w * (omegaCylinderCodePot hq (omegaHaarBlockCode u A)).fn w =
    r181PBScaledRate q (Word.depth u) * (omegaCylinderCodePot hq (omegaHaarBlockCode u A)).fn w
  rw [omegaHaarBlockCodePot_values hq u A hA w]
  cases w with
  | nil => exact (zero_mul _).trans (mul_zero _).symm
  | cons c v =>
    change r181PBScaledRate q (Word.depth v) * (if v = u then A c.idx else 𝟘) =
      r181PBScaledRate q (Word.depth u) * (if v = u then A c.idx else 𝟘)
    by_cases he : v = u
    · subst v
      rfl
    · rw [ite_eq_right he,mul_zero,mul_zero]

theorem r181PBScaledPot_constant (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : QStar) :
    FinPot.Eqv (r181PBScaledPot (omegaCylinderCodePot hq (omegaHaarConstantCode q a))) FinPot.zero := by
  intro w
  cases w with
  | nil => exact zero_mul _
  | cons c u =>
    change r181PBScaledRate q (Word.depth u) * (omegaCylinderCodePot hq (omegaHaarConstantCode q a)).fn (c::u) = 𝟘
    rw [omegaHaarConstantCodePot_cons,mul_zero]

theorem r181PBScaled_density_offDiagonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    ((𝟙+𝟙)*(natCast q+𝟙))*r165DensityMatrix q hq n a b + ((𝟙+𝟙)*(natCast q + -𝟙)) =
      -((natCast q + -𝟙)*r181PBScaledKernel q (r165CommonPrefixDepth a b)) := by
  rw [r165DensityMatrix_offDiagonal q n hq a b ha hb hne,mul_neg,add_comm,← LocalStar.neg_sub_eq,
    r181PBScaledKernel_affine]

end Rootless
end LocalStar
