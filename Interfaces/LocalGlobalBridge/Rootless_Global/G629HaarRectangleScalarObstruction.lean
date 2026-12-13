import Rootless_Global.G628HaarNonunaryAdmissibleRectangle
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r172Complement_cancel (a z m : TreeR QStar)
    (h : a*(𝟙 + -(z*m)) = z*(𝟙 + -(a*m))) : a=z := by
  rw [left_distrib,mul_one,mul_neg,left_distrib,mul_one,mul_neg] at h
  have he : z*(a*m) = a*(z*m) := mul_left_comm z a m
  rw [he] at h
  exact CRing.add_right_cancel h

theorem r172LeftNorm_gap (a z m k : TreeR QStar) (ha : a ≠ 𝟘) (haz : a ≠ z)
    (hk : (k*k)*(z*(𝟙 + -(z*m))) = a*(𝟙 + -(a*m))) : a + -(z*k) ≠ 𝟘 := by
  intro hg
  have he := CRing.eq_of_add_neg_eq_zero hg
  have hc : a*(a*(𝟙 + -(z*m))) = a*(z*(𝟙 + -(a*m))) := calc
    _ = (z*k)*((z*k)*(𝟙 + -(z*m))) := by rw [← he]
    _ = z*((k*k)*(z*(𝟙 + -(z*m)))) := by simp only [mul_left_comm,mul_assoc]
    _ = z*(a*(𝟙 + -(a*m))) := congrArg (fun t => z*t) hk
    _ = _ := mul_left_comm z a _
  exact haz (r172Complement_cancel a z m (TreeR.mul_left_cancel_of_ne ha hc))

theorem r172RightNorm_gap (z m n l : TreeR QStar) (hmn : m ≠ n)
    (hu : (𝟙 + -(z*m)) ≠ 𝟘)
    (hl : (l*l)*(n*(𝟙 + -(z*n))) = m*(𝟙 + -(z*m))) :
    (𝟙 + -(z*m)) + -(l*(𝟙 + -(z*n))) ≠ 𝟘 := by
  intro hg
  have he := CRing.eq_of_add_neg_eq_zero hg
  let U := (𝟙 : TreeR QStar) + -(z*m)
  let V := (𝟙 : TreeR QStar) + -(z*n)
  change U = l*V at he
  change (l*l)*(n*V) = m*U at hl
  have hc : U*(n*U) = U*(m*V) := calc
    _ = (l*V)*(n*(l*V)) := by rw [← he]
    _ = ((l*l)*(n*V))*V := by simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = (m*U)*V := congrArg (fun t => t*V) hl
    _ = _ := by simp only [mul_left_comm,mul_assoc]
  have hh := TreeR.mul_left_cancel_of_ne hu hc
  change n*(𝟙 + -(z*m)) = m*(𝟙 + -(z*n)) at hh
  rw [mul_comm z m,mul_comm z n] at hh
  exact hmn (r172Complement_cancel n m z hh).symm

open PolyId

theorem r172PathGap_cert :
    polyCheck (((PE.var TreeN.zero) + -((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*((PE.one + -((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.one + -((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) (((PE.var TreeN.zero) + -((PE.var (TreeN.succ TreeN.zero))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero) + -((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var TreeN.zero) + -((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*((PE.var TreeN.zero) + -((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by
  decide +kernel

theorem r172PathGap_identity (a z m n k l : TreeR QStar) :
    let g := a + -(z*k)
    g*((𝟙 + -(z*m)) + -(l*(𝟙 + -(z*n)))) =
      (a + -(z*(k+m*g + -(n*(l*g))))) + -(l*g) := by
  dsimp only
  exact polyCheck_sound (ρ := lookup [a,z,m,n,k,l]) r172PathGap_cert

theorem r172Rectangle_scalar_obstruction (a z m n k l t : TreeR QStar)
    (ha : a ≠ 𝟘) (haz : a ≠ z) (hmn : m ≠ n) (hu : (𝟙 + -(z*m)) ≠ 𝟘)
    (hk : (k*k)*(z*(𝟙 + -(z*m))) = a*(𝟙 + -(a*m)))
    (hl : (l*l)*(n*(𝟙 + -(z*n))) = m*(𝟙 + -(z*m))) :
    let g := a + -(z*k)
    ¬ (k+m*g + -(n*(l*g)) = t ∧ l*g = a + -(z*t)) := by
  dsimp only
  rintro ⟨hs,ht⟩
  have h := r172PathGap_identity a z m n k l
  dsimp only at h
  rw [hs,← ht,add_neg_cancel] at h
  exact (TreeR.mul_ne_zero' (r172LeftNorm_gap a z m k ha haz hk)
    (r172RightNorm_gap z m n l hmn hu hl)) h

end Rootless
end LocalStar
