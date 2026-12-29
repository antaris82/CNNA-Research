import NativeMixModulus

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixAngleBudget
open RationalQuarterCrossing RationalTargetCrossing RationalQuarterLift RationalTargetLift
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "epsQ" => eps (K := QStar)
local notation "cap" => MarkerModulus.precision

def precision (k : TreeN) : TreeN := s ((s (s k))+(s (s k)))

theorem target_accuracy (a t : Q) (b v : F) (k : TreeN)
    (ha : 𝟘 ≤ a) (hb : a < 𝟙) (ht : 𝟘 ≤ t) (ht1 : t ≤ 𝟙)
    (hpos : 𝟘 ≤ b) (hs : b*b = ofQ (defect a)) (hv : 𝟘 ≤ v)
    (hn : ofQ t*ofQ t+v*v = 𝟙) (hgap : gap a ≤ epsQ (precision k)) :
    let z := lift b (orbit a (index a t) (𝟙,𝟘))
    (z.1 + -ofQ t)*(z.1 + -ofQ t)+(z.2 + -v)*(z.2 + -v) ≤ cap k := by
    let j := s (s k)
    let z := lift b (orbit a (index a t) (𝟙,𝟘))
    let g := z.1 + -ofQ t
    have hg := TOField.add_le_add hgap hgap
    change gap a+gap a ≤ epsQ (s (j+j))+epsQ (s (j+j)) at hg
    rw [eps_succ_add] at hg
    have hsq := TreeR.ofQ_le_ofQ (target_gap_sq a t ha hb ht ht1)
    rw [ofQ_mul,ofQ_add,ofQ_neg] at hsq
    have hgg : g*g ≤ cap j*cap j := by
      apply TreeR.le_trans hsq
      have hh := TreeR.ofQ_le_ofQ hg
      rw [eps_add,ofQ_mul] at hh
      exact hh
    have hposj : (𝟘 : F) ≤ cap j := TreeR.ofQ_le_ofQ (eps_nonneg j)
    have hgj : g ≤ cap j := square_order _ _ hposj hgg
    have hc : cap j ≤ (𝟙 : F) := TreeR.ofQ_le_ofQ (eps_le_one j)
    have hcap := TreeR.mul_le_mul_of_nonneg_left hposj hc
    rw [mul_one] at hcap
    have htotal := target_norm_error a t b v ha hb ht ht1 hpos hs hv hn
    apply TreeR.le_trans htotal
    have hfirst : ofQ (gap a+gap a) ≤ cap j := by
      apply TreeR.le_trans (TreeR.ofQ_le_ofQ hg)
      rw [eps_add,ofQ_mul]
      exact hcap
    have hsum := TreeR.add_le_add hfirst (TreeR.add_le_add hgj hgj)
    apply TreeR.le_trans hsum
    have hmore := TreeR.add_le_add (by
      have h := TreeR.add_le_add_left (cap j) hposj
      rw [add_zero] at h
      exact h) (TreeR.le_refl (cap j+cap j))
    apply TreeR.le_trans hmore
    unfold j
    rw [FiniteMarker.cap_double,FiniteMarker.cap_double]
    exact TreeR.le_refl _

end LocalStar.Rootless.NativeMixAngleBudget
