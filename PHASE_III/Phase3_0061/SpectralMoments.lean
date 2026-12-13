import Rootless_Global.G690HaarSpectralCounting
import Rootless_Global.G215RationalLayerRecursion

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy PolyId

local notation "pw" => omegaRationalLayerPower

private theorem p3bk_power_mul (a b : QStar) (n : TreeN) : pw (a*b) n = pw a n * pw b n := by
  induction n with
  | nil => change (𝟙 : QStar) = 𝟙*𝟙; rw [one_mul]
  | cons c n ih =>
    change (a*b)*pw (a*b) n = (a*pw a n)*(b*pw b n)
    rw [ih,mul_mul_mul_comm]

def p3bkZetaPartial (b k : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => p3bkZetaPartial b k n + r181HaarMultiplicity b n * pw (inv (omegaHaarEnergyRate (TreeN.succ b) n)) (TreeN.succ (TreeN.succ k))

theorem p3bk_zeta_term (b k n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    r181HaarMultiplicity b n * pw (inv (omegaHaarEnergyRate (TreeN.succ b) n)) (TreeN.succ (TreeN.succ k)) =
      pw (inv (omegaHaarEnergyRate (TreeN.succ b) n)) (TreeN.succ k) := by
  rw [r181HaarMultiplicity_rate,omegaLayerPower_succ,← mul_assoc,TField.mul_inv_cancel' (ne_zero_of_pos (r181HaarRate_pos b n hb)),one_mul]

private theorem p3bk_rate_step (b n : TreeN) :
    omegaHaarEnergyRate (TreeN.succ b) (TreeN.succ n) =
      natCast (TreeN.succ b) * omegaHaarEnergyRate (TreeN.succ b) n := by
  unfold omegaHaarEnergyRate
  change (natCast (TreeN.succ b)+ -𝟙)*(natCast (TreeN.succ b)*omegaWordLevelCount (TreeN.succ b) n) =
      natCast (TreeN.succ b)*((natCast (TreeN.succ b)+ -𝟙)*omegaWordLevelCount (TreeN.succ b) n)
  rw [mul_left_comm]

theorem p3bk_zeta_rate_power (b k n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    pw (inv (omegaHaarEnergyRate (TreeN.succ b) n)) (TreeN.succ k) =
      pw (inv (natCast b)) (TreeN.succ k) * pw (pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)) n := by
  induction n with
  | nil =>
    change pw (inv ((natCast (TreeN.succ b)+ -𝟙)*(𝟙 : QStar))) (TreeN.succ k) = pw (inv (natCast b)) (TreeN.succ k)*𝟙
    rw [mul_one,mul_one,r181Arity_difference]
  | cons c n ih =>
    cases c
    rw [show (UnitChild.only::n : TreeN) = TreeN.succ n from rfl,p3bk_rate_step,
      inv_mul_distrib (ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ b))) (ne_zero_of_pos (r181HaarRate_pos b n hb)),p3bk_power_mul,ih,omegaLayerPower_succ (pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)) n]
    rw [mul_left_comm]

private theorem p3bk_geo_cert : polyCheck
    (PE.var TreeN.zero*(PE.one + -PE.var TreeN.one) + (PE.one + -PE.var (TreeN.succ TreeN.one))* (PE.var TreeN.zero*PE.var TreeN.one))
    (PE.var TreeN.zero*(PE.one + -(PE.var (TreeN.succ TreeN.one)*PE.var TreeN.one))) = true := by
  decide +kernel

theorem p3bk_zeta_partial_closed (b k N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    let c := pw (inv (natCast b)) (TreeN.succ k)
    let r := pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)
    (𝟙 + -r)*p3bkZetaPartial b k N = c*(𝟙 + -pw r N) := by
  dsimp only
  induction N with
  | nil => change (𝟙 + -pw (inv (natCast (TreeN.succ b))) (TreeN.succ k))*(𝟘 : QStar) = _*(𝟙 + -𝟙); rw [mul_zero,add_neg_cancel,mul_zero]
  | cons u n ih =>
    cases u
    let c := pw (inv (natCast b)) (TreeN.succ k)
    let r := pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)
    change (𝟙 + -r)*(p3bkZetaPartial b k n + r181HaarMultiplicity b n * pw (inv (omegaHaarEnergyRate (TreeN.succ b) n)) (TreeN.succ (TreeN.succ k))) = c*(𝟙 + -(r*pw r n))
    rw [p3bk_zeta_term b k n hb,p3bk_zeta_rate_power b k n hb,left_distrib,ih]
    exact polyCheck_sound (lookup [c,pw r n,r]) p3bk_geo_cert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bkZetaPartial
#print axioms LocalStar.Rootless.p3bk_zeta_term
#print axioms LocalStar.Rootless.p3bk_zeta_rate_power
#print axioms LocalStar.Rootless.p3bk_zeta_partial_closed
