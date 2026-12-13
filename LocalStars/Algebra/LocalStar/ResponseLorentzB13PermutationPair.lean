module

public import LocalStar.ResponseLorentzB13PermutationPrelude
public import LocalStar.ResponseLorentzB13MetricPair

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13p_pair_perm (σ : CPerm four) (x y : LV four → QStar) :
    b13mPair (fun u => x (lvMap σ u)) (fun u => y (lvMap σ u)) =
      b13mPair x y := by
  change sumV four (fun u => (fun w => x w * y w) (lvMap σ u)) =
    sumV four (fun w => x w * y w)
  exact sumV_perm σ (fun w => x w * y w)

theorem b13p_longitudinal_pair_perm (σ : CPerm four) (y : LV four → QStar) :
    b13mPair b13c_longitudinal (fun u => y (lvMap σ u)) =
      b13mPair b13c_longitudinal y := by
  unfold b13mPair
  calc
    sumV four (fun u => b13c_longitudinal u * y (lvMap σ u)) =
      sumV four (fun u => b13c_longitudinal (lvMap σ u) * y (lvMap σ u)) := by
        apply sumV_congr
        intro u
        rw [b13r_longitudinal_perm σ u]
    _ = sumV four (fun u => b13c_longitudinal u * y u) :=
      b13p_pair_perm σ b13c_longitudinal y

end PLie
end LocalStar
