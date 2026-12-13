module

public import LocalStar.ResponseLorentzB13GramMatrix
public import LocalStar.ChildPerm

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13r_longitudinal_perm (σ : CPerm four) (u : LV four) :
    b13c_longitudinal (lvMap σ u) = b13c_longitudinal u := by
  cases u with
  | center => rfl
  | leaf i =>
      exact (b13c_longitudinal_leaf (σ.fwd i)).trans
        (b13c_longitudinal_leaf i).symm

theorem b13r_zero_sum_perm (σ : CPerm four) (v : LV four → QStar)
    (hv : sumV four v = 𝟘) :
    sumV four (fun u => v (lvMap σ u)) = 𝟘 :=
  (sumV_perm σ v).trans hv

end PLie
end LocalStar
