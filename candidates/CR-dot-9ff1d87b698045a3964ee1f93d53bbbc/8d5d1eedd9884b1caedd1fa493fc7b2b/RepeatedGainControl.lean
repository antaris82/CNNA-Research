import TriangularDescendantSummation

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless.RepeatedGainControl
open RationalRecurrenceSummation

local notation "s" => TreeN.succ
local notation "z" => TreeN.zero
private abbrev h : QStar := eps TreeN.one

def ramp (n : TreeN) : QStar := (natCast n + 𝟙)*eps n

private theorem ramp_sub {K : Type} [CRing K] (a v k : K) :
    ((𝟙+a)+𝟙)*(k*v) + -(k*((a+𝟙)*v)) = k*v := by
  let A := PE.var TreeN.zero
  let V := PE.var TreeN.one
  let K := PE.var TreeN.two
  let O := PE.one
  have hc : polyCheck (((O+A)+O)*(K*V) + -(K*((A+O)*V))) (K*V) = true := by
    decide +kernel
  exact polyCheck_sound (lookup [a,v,k]) hc

private theorem eps_step (n : TreeN) : (eps (s n) : QStar) = h*eps n := by
  change eps (TreeN.one+n) = _
  exact eps_add (K := QStar) _ _

theorem repeated_gain_first (n : TreeN) : difference h ramp n = h*eps n := by
  unfold difference ramp
  rw [eps_step]
  change ((𝟙+natCast n)+𝟙)*(h*eps n) + -(h*((natCast n+𝟙)*eps n)) = _
  exact ramp_sub _ _ _

theorem repeated_gain_second (n : TreeN) :
    annihilate [h,h] ramp n = 𝟘 := by
  change difference h (difference h ramp) n = 𝟘
  change difference h ramp (s n) + -(h * difference h ramp n) = 𝟘
  rw [repeated_gain_first (s n),repeated_gain_first n,eps_step,add_neg_cancel]

local instance : DecidableEq QStar := LocalStar.decEqK

theorem repeated_gain_nontrivial : difference h ramp z ≠ 𝟘 := by
  rw [repeated_gain_first]
  decide +kernel

theorem repeated_gain_exact_certificate :
    rationalSum [h,h] ramp = (𝟙+𝟙 : QStar)+(𝟙+𝟙) := by
  change inv (𝟙+ -h)*(inv (𝟙+ -h)*(𝟘+difference h ramp z)+ramp z) = _
  rw [repeated_gain_first]
  decide +kernel

end LocalStar.Rootless.RepeatedGainControl
