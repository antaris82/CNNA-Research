import LocalStar.PolyIdentity
import TreeAnalysis.FoundationsClosure

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open PolyId

private theorem r229_cert_zero_eig0 : polyCheck PE.zero (PE.zero*PE.one) = true := by decide +kernel
theorem r229_scalar_zero_eig0 (l n : TreeR QStar) : (𝟘 : TreeR QStar) = (𝟘*𝟙) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_zero_eig0
private theorem r229_cert_zero_eig1 : polyCheck (PE.one+(-(((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))*(PE.var TreeN.zero)))) ((PE.zero*(-((PE.one+(PE.var TreeN.zero))*((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero)))))))+((-PE.one)*(((PE.var TreeN.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
theorem r229_scalar_zero_eig1 (l n : TreeR QStar) (hn : n * ((𝟙 + -l)*l) = 𝟙) : (𝟙+(-((n*(𝟙+(-l)))*l))) = (𝟘*(-((𝟙+l)*(n*(𝟙+(-l)))))) := by
  calc
    _ = ((𝟘*(-((𝟙+l)*(n*(𝟙+(-l))))))+((-𝟙)*((n*((𝟙+(-l))*l))+(-𝟙)))) := polyCheck_sound (ρ := lookup [l,n]) r229_cert_zero_eig1
    _ = _ := by rw [hn,add_neg_cancel,mul_zero,add_zero]
private theorem r229_cert_zero_eig2 : polyCheck ((-((PE.one+(PE.var TreeN.zero))*((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))))+(((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))*(PE.one+(PE.var TreeN.zero)))) (PE.zero*((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))) = true := by decide +kernel
theorem r229_scalar_zero_eig2 (l n : TreeR QStar) : ((-((𝟙+l)*(n*(𝟙+(-l)))))+((n*(𝟙+(-l)))*(𝟙+l))) = (𝟘*(n*(𝟙+(-l)))) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_zero_eig2
private theorem r229_cert_zero_at_zero : polyCheck (PE.one+(((-((PE.one+(PE.var TreeN.zero))*((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))))*PE.zero)+(((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))*(PE.zero*PE.zero)))) PE.one = true := by decide +kernel
theorem r229_scalar_zero_at_zero (l n : TreeR QStar) : (𝟙+(((-((𝟙+l)*(n*(𝟙+(-l)))))*𝟘)+((n*(𝟙+(-l)))*(𝟘*𝟘)))) = 𝟙 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_zero_at_zero
private theorem r229_cert_zero_at_middle : polyCheck (PE.one+(((-((PE.one+(PE.var TreeN.zero))*((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))))*(PE.var TreeN.zero))+(((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))*((PE.var TreeN.zero)*(PE.var TreeN.zero))))) (PE.zero+((-PE.one)*(((PE.var TreeN.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
theorem r229_scalar_zero_at_middle (l n : TreeR QStar) (hn : n * ((𝟙 + -l)*l) = 𝟙) : (𝟙+(((-((𝟙+l)*(n*(𝟙+(-l)))))*l)+((n*(𝟙+(-l)))*(l*l)))) = 𝟘 := by
  calc
    _ = (𝟘+((-𝟙)*((n*((𝟙+(-l))*l))+(-𝟙)))) := polyCheck_sound (ρ := lookup [l,n]) r229_cert_zero_at_middle
    _ = _ := by rw [hn,add_neg_cancel,mul_zero,add_zero]
private theorem r229_cert_zero_at_one : polyCheck (PE.one+(((-((PE.one+(PE.var TreeN.zero))*((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))))*PE.one)+(((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))*(PE.one*PE.one)))) (PE.zero+((-PE.one)*(((PE.var TreeN.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
theorem r229_scalar_zero_at_one (l n : TreeR QStar) (hn : n * ((𝟙 + -l)*l) = 𝟙) : (𝟙+(((-((𝟙+l)*(n*(𝟙+(-l)))))*𝟙)+((n*(𝟙+(-l)))*(𝟙*𝟙)))) = 𝟘 := by
  calc
    _ = (𝟘+((-𝟙)*((n*((𝟙+(-l))*l))+(-𝟙)))) := polyCheck_sound (ρ := lookup [l,n]) r229_cert_zero_at_one
    _ = _ := by rw [hn,add_neg_cancel,mul_zero,add_zero]
private theorem r229_cert_middle_eig0 : polyCheck PE.zero ((PE.var TreeN.zero)*PE.zero) = true := by decide +kernel
theorem r229_scalar_middle_eig0 (l n : TreeR QStar) : 𝟘 = (l*𝟘) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_middle_eig0
private theorem r229_cert_middle_eig1 : polyCheck (PE.zero+(-((-(PE.var TreeN.one))*(PE.var TreeN.zero)))) ((PE.var TreeN.zero)*(PE.var TreeN.one)) = true := by decide +kernel
theorem r229_scalar_middle_eig1 (l n : TreeR QStar) : (𝟘+(-((-n)*l))) = (l*n) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_middle_eig1
private theorem r229_cert_middle_eig2 : polyCheck ((PE.var TreeN.one)+((-(PE.var TreeN.one))*(PE.one+(PE.var TreeN.zero)))) ((PE.var TreeN.zero)*(-(PE.var TreeN.one))) = true := by decide +kernel
theorem r229_scalar_middle_eig2 (l n : TreeR QStar) : (n+((-n)*(𝟙+l))) = (l*(-n)) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_middle_eig2
private theorem r229_cert_middle_at_zero : polyCheck (PE.zero+(((PE.var TreeN.one)*PE.zero)+((-(PE.var TreeN.one))*(PE.zero*PE.zero)))) PE.zero = true := by decide +kernel
theorem r229_scalar_middle_at_zero (l n : TreeR QStar) : (𝟘+((n*𝟘)+((-n)*(𝟘*𝟘)))) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_middle_at_zero
private theorem r229_cert_middle_at_middle : polyCheck (PE.zero+(((PE.var TreeN.one)*(PE.var TreeN.zero))+((-(PE.var TreeN.one))*((PE.var TreeN.zero)*(PE.var TreeN.zero))))) (PE.one+(PE.one*(((PE.var TreeN.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
theorem r229_scalar_middle_at_middle (l n : TreeR QStar) (hn : n * ((𝟙 + -l)*l) = 𝟙) : (𝟘+((n*l)+((-n)*(l*l)))) = 𝟙 := by
  calc
    _ = (𝟙+(𝟙*((n*((𝟙+(-l))*l))+(-𝟙)))) := polyCheck_sound (ρ := lookup [l,n]) r229_cert_middle_at_middle
    _ = _ := by rw [hn,add_neg_cancel,mul_zero,add_zero]
private theorem r229_cert_middle_at_one : polyCheck (PE.zero+(((PE.var TreeN.one)*PE.one)+((-(PE.var TreeN.one))*(PE.one*PE.one)))) PE.zero = true := by decide +kernel
theorem r229_scalar_middle_at_one (l n : TreeR QStar) : (𝟘+((n*𝟙)+((-n)*(𝟙*𝟙)))) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_middle_at_one
private theorem r229_cert_one_eig0 : polyCheck PE.zero (PE.one*PE.zero) = true := by decide +kernel
theorem r229_scalar_one_eig0 (l n : TreeR QStar) : (𝟘 : TreeR QStar) = (𝟙*𝟘) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_one_eig0
private theorem r229_cert_one_eig1 : polyCheck (PE.zero+(-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero)))) (PE.one*(-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero)))) = true := by decide +kernel
theorem r229_scalar_one_eig1 (l n : TreeR QStar) : (𝟘+(-((n*l)*l))) = (𝟙*(-((n*l)*l))) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_one_eig1
private theorem r229_cert_one_eig2 : polyCheck ((-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero)))+(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.one+(PE.var TreeN.zero)))) (PE.one*((PE.var TreeN.one)*(PE.var TreeN.zero))) = true := by decide +kernel
theorem r229_scalar_one_eig2 (l n : TreeR QStar) : ((-((n*l)*l))+((n*l)*(𝟙+l))) = (𝟙*(n*l)) := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_one_eig2
private theorem r229_cert_one_at_zero : polyCheck (PE.zero+(((-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero)))*PE.zero)+(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.zero*PE.zero)))) PE.zero = true := by decide +kernel
theorem r229_scalar_one_at_zero (l n : TreeR QStar) : (𝟘+(((-((n*l)*l))*𝟘)+((n*l)*(𝟘*𝟘)))) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_one_at_zero
private theorem r229_cert_one_at_middle : polyCheck (PE.zero+(((-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero)))*(PE.var TreeN.zero))+(((PE.var TreeN.one)*(PE.var TreeN.zero))*((PE.var TreeN.zero)*(PE.var TreeN.zero))))) PE.zero = true := by decide +kernel
theorem r229_scalar_one_at_middle (l n : TreeR QStar) : (𝟘+(((-((n*l)*l))*l)+((n*l)*(l*l)))) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_one_at_middle
private theorem r229_cert_one_at_one : polyCheck (PE.zero+(((-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero)))*PE.one)+(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.one*PE.one)))) (PE.one+(PE.one*(((PE.var TreeN.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
theorem r229_scalar_one_at_one (l n : TreeR QStar) (hn : n * ((𝟙 + -l)*l) = 𝟙) : (𝟘+(((-((n*l)*l))*𝟙)+((n*l)*(𝟙*𝟙)))) = 𝟙 := by
  calc
    _ = (𝟙+(𝟙*((n*((𝟙+(-l))*l))+(-𝟙)))) := polyCheck_sound (ρ := lookup [l,n]) r229_cert_one_at_one
    _ = _ := by rw [hn,add_neg_cancel,mul_zero,add_zero]
private theorem r229_cert_sum0 : polyCheck (PE.one+(PE.zero+PE.zero)) PE.one = true := by decide +kernel
theorem r229_scalar_sum0 (l n : TreeR QStar) : ((𝟙 : TreeR QStar)+(𝟘+𝟘)) = 𝟙 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_sum0
private theorem r229_cert_recon0 : polyCheck (((PE.var TreeN.zero)*PE.zero)+PE.zero) PE.zero = true := by decide +kernel
theorem r229_scalar_recon0 (l n : TreeR QStar) : ((l*𝟘)+𝟘) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_recon0
private theorem r229_cert_sum1 : polyCheck ((-((PE.one+(PE.var TreeN.zero))*((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))))+((PE.var TreeN.one)+(-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero))))) PE.zero = true := by decide +kernel
theorem r229_scalar_sum1 (l n : TreeR QStar) : ((-((𝟙+l)*(n*(𝟙+(-l)))))+(n+(-((n*l)*l)))) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_sum1
private theorem r229_cert_recon1 : polyCheck (((PE.var TreeN.zero)*(PE.var TreeN.one))+(-(((PE.var TreeN.one)*(PE.var TreeN.zero))*(PE.var TreeN.zero)))) (PE.one+(PE.one*(((PE.var TreeN.one)*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))+(-PE.one)))) = true := by decide +kernel
theorem r229_scalar_recon1 (l n : TreeR QStar) (hn : n * ((𝟙 + -l)*l) = 𝟙) : ((l*n)+(-((n*l)*l))) = 𝟙 := by
  calc
    _ = (𝟙+(𝟙*((n*((𝟙+(-l))*l))+(-𝟙)))) := polyCheck_sound (ρ := lookup [l,n]) r229_cert_recon1
    _ = _ := by rw [hn,add_neg_cancel,mul_zero,add_zero]
private theorem r229_cert_sum2 : polyCheck (((PE.var TreeN.one)*(PE.one+(-(PE.var TreeN.zero))))+((-(PE.var TreeN.one))+((PE.var TreeN.one)*(PE.var TreeN.zero)))) PE.zero = true := by decide +kernel
theorem r229_scalar_sum2 (l n : TreeR QStar) : ((n*(𝟙+(-l)))+((-n)+(n*l))) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_sum2
private theorem r229_cert_recon2 : polyCheck (((PE.var TreeN.zero)*(-(PE.var TreeN.one)))+((PE.var TreeN.one)*(PE.var TreeN.zero))) PE.zero = true := by decide +kernel
theorem r229_scalar_recon2 (l n : TreeR QStar) : ((l*(-n))+(n*l)) = 𝟘 := by
  exact polyCheck_sound (ρ := lookup [l,n]) r229_cert_recon2
private theorem r229_cert_shift : polyCheck (((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(((PE.one+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))) ((((PE.var TreeN.zero)+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(((PE.var (TreeN.succ TreeN.zero))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.one+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))) = true := by decide +kernel
theorem r229_alg_shift (c0 c1 c2 l x y z : TreeR QStar) : ((c0*y)+((c1*z)+(c2*(((𝟙+l)*z)+(-(l*y)))))) = (((c0+(-(c2*l)))*y)+((c1+(c2*(𝟙+l)))*z)) :=
  polyCheck_sound (ρ := lookup [c0,c1,c2,l,x,y,z]) r229_cert_shift
private theorem r229_cert_add : polyCheck ((((PE.var TreeN.zero)*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))))+(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))))))) ((((PE.var TreeN.zero)+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))))+((((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))+(((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))))) = true := by decide +kernel
theorem r229_alg_add (a0 a1 a2 b0 b1 b2 x y z : TreeR QStar) : (((a0*x)+((a1*y)+(a2*z)))+((b0*x)+((b1*y)+(b2*z)))) = (((a0+b0)*x)+(((a1+b1)*y)+((a2+b2)*z))) :=
  polyCheck_sound (ρ := lookup [a0,a1,a2,b0,b1,b2,x,y,z]) r229_cert_add

end LocalStar.Rootless
