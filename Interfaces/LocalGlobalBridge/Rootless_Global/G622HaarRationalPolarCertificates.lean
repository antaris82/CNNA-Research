import Rootless_Global.G619HaarRationalMarkingWitness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy
open PolyId

theorem r170Ratio_clear (n : TreeN) (d : TreeN) (hd : TreeN.PathLT TreeN.zero d) :
    r169RatioQ n d * natCast d = natCast n := by
  unfold r169RatioQ
  rw [mul_assoc,inv_mul_cancel' (natCast_ne_zero_of_pos hd),mul_one]

theorem r170Ratio_pos (n d : TreeN) (hn : TreeN.PathLT TreeN.zero n) (hd : TreeN.PathLT TreeN.zero d) :
    𝟘 < r169RatioQ n d := by
  unfold r169RatioQ
  exact mul_pos (natCast_pos hn) (inv_pos (natCast_pos hd))

theorem r170Weight_ratio (n : TreeN) : r168WeightQ n = r169RatioQ n (TreeN.succ n) := by
  apply mul_left_cancel' (natCast_succ_ne_zero (K := QStar) n)
  rw [mul_comm (natCast (TreeN.succ n)) (r168WeightQ n),r168WeightQ_mul_count,
    mul_comm (natCast (TreeN.succ n)) (r169RatioQ n (TreeN.succ n)),r170Ratio_clear n _ (TreeN.zero_lt_succ n)]

def r170ResidualDenom (n k : TreeN) : QStar :=
  natCast (TreeN.succ n) * (natCast (TreeN.succ k) * natCast (TreeN.succ k))

def r170ResidualNumer (n k : TreeN) : QStar := natCast k * natCast (TreeN.succ (n+k))

theorem r170ResidualDenom_ne_zero (n k : TreeN) : r170ResidualDenom n k ≠ 𝟘 :=
  mul_ne_zero' (natCast_succ_ne_zero n) (mul_ne_zero' (natCast_succ_ne_zero k) (natCast_succ_ne_zero k))

theorem r170ResidualNumer_cert :
    polyCheck ((PE.one+PE.var TreeN.zero)*(PE.one+PE.var TreeN.one)+ -(PE.var TreeN.zero*PE.var TreeN.one))
      (PE.one+(PE.var TreeN.zero+PE.var TreeN.one)) = true := by
  decide +kernel

theorem r170Residual_core_clear (n k : TreeN) :
    ((𝟙 : QStar) + -(r168WeightQ n*r168WeightQ k)) * (natCast (TreeN.succ n)*natCast (TreeN.succ k)) =
      natCast (TreeN.succ (n+k)) := by
  rw [right_distrib,one_mul,neg_mul,mul_mul_mul_comm,r168WeightQ_mul_count,r168WeightQ_mul_count]
  change ((𝟙 : QStar) + natCast n)*(𝟙 + natCast k) + -(natCast n*natCast k) = 𝟙 + natCast (n+k)
  rw [natCast_add]
  exact polyCheck_sound (ρ := lookup [natCast n,natCast k]) r170ResidualNumer_cert

theorem r170Residual_clear (n k : TreeN) :
    r168ResidualWeightQ n k * r170ResidualDenom n k = r170ResidualNumer n k := by
  unfold r168ResidualWeightQ r170ResidualDenom r170ResidualNumer
  calc
    (r168WeightQ k*(𝟙 + -(r168WeightQ n*r168WeightQ k))) *
        (natCast (TreeN.succ n)*(natCast (TreeN.succ k)*natCast (TreeN.succ k))) =
        (r168WeightQ k*natCast (TreeN.succ k))*
        ((𝟙 + -(r168WeightQ n*r168WeightQ k))*(natCast (TreeN.succ n)*natCast (TreeN.succ k))) := by
          simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = natCast k*natCast (TreeN.succ (n+k)) := by rw [r168WeightQ_mul_count,r170Residual_core_clear]

theorem r170Residual_scale_of_cross (n k n' k' r s : TreeN) (hs : TreeN.PathLT TreeN.zero s)
    (hc : (natCast r*natCast r)*(r170ResidualNumer n' k'*r170ResidualDenom n k) =
      (natCast s*natCast s)*(r170ResidualNumer n k*r170ResidualDenom n' k')) :
    (r169RatioQ r s*r169RatioQ r s)*r168ResidualWeightQ n' k' = r168ResidualWeightQ n k := by
  let t : QStar := natCast s
  let x := r168ResidualWeightQ n k
  let y := r168ResidualWeightQ n' k'
  let a := r170ResidualDenom n k
  let b := r170ResidualDenom n' k'
  let q := r169RatioQ r s
  have ht : t ≠ 𝟘 := natCast_ne_zero_of_pos hs
  have hq : q*t = natCast r := r170Ratio_clear r s hs
  have hx : x*a = r170ResidualNumer n k := r170Residual_clear n k
  have hy : y*b = r170ResidualNumer n' k' := r170Residual_clear n' k'
  apply mul_left_cancel' (mul_ne_zero' (mul_ne_zero' ht ht)
    (mul_ne_zero' (r170ResidualDenom_ne_zero n k) (r170ResidualDenom_ne_zero n' k')))
  change ((t*t)*(a*b))*((q*q)*y) = ((t*t)*(a*b))*x
  calc
    ((t*t)*(a*b))*((q*q)*y) = ((q*t)*(q*t))*((y*b)*a) := by simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = (natCast r*natCast r)*(r170ResidualNumer n' k'*a) := by rw [hq,hy]
    _ = (natCast s*natCast s)*(r170ResidualNumer n k*b) := hc
    _ = ((t*t)*(a*b))*x := by rw [← hx]; simp only [mul_comm,mul_left_comm,mul_assoc]; rfl

theorem r170Ratio_eq_of_cross (n d a b : TreeN)
    (hd : TreeN.PathLT TreeN.zero d) (hb : TreeN.PathLT TreeN.zero b)
    (h : (natCast (K := QStar) n)*natCast b = natCast a*natCast d) :
    r169RatioQ n d = r169RatioQ a b := by
  apply mul_left_cancel' (mul_ne_zero' (natCast_ne_zero_of_pos hd) (natCast_ne_zero_of_pos hb))
  calc
    (natCast d*natCast b)*r169RatioQ n d = (r169RatioQ n d*natCast d)*natCast b := by
      simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = natCast n*natCast b := by rw [r170Ratio_clear n d hd]
    _ = natCast a*natCast d := h
    _ = (natCast d*natCast b)*r169RatioQ a b := by
      rw [show (natCast d*natCast b)*r169RatioQ a b = (r169RatioQ a b*natCast b)*natCast d by
        simp only [mul_comm,mul_assoc],r170Ratio_clear a b hb]

theorem r170Ratio_mul_of_cross (n d a b c e : TreeN)
    (hd : TreeN.PathLT TreeN.zero d) (hb : TreeN.PathLT TreeN.zero b) (he : TreeN.PathLT TreeN.zero e)
    (h : (natCast (K := QStar) n*natCast a)*natCast e = natCast c*(natCast d*natCast b)) :
    r169RatioQ n d*r169RatioQ a b = r169RatioQ c e := by
  apply mul_left_cancel' (mul_ne_zero' (mul_ne_zero' (natCast_ne_zero_of_pos hd) (natCast_ne_zero_of_pos hb))
    (natCast_ne_zero_of_pos he))
  calc
    ((natCast d*natCast b)*natCast e)*(r169RatioQ n d*r169RatioQ a b) =
        ((r169RatioQ n d*natCast d)*(r169RatioQ a b*natCast b))*natCast e := by
          simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = (natCast n*natCast a)*natCast e := by rw [r170Ratio_clear n d hd,r170Ratio_clear a b hb]
    _ = natCast c*(natCast d*natCast b) := h
    _ = ((natCast d*natCast b)*natCast e)*r169RatioQ c e := by
      rw [show ((natCast d*natCast b)*natCast e)*r169RatioQ c e =
        (r169RatioQ c e*natCast e)*(natCast d*natCast b) by simp only [mul_comm,mul_assoc],
        r170Ratio_clear c e he]

theorem r170Ratio_sub_same (n a c d : TreeN) (h : n+c=a) :
    r169RatioQ n d + -r169RatioQ a d = -r169RatioQ c d := by
  unfold r169RatioQ
  rw [← neg_mul,← right_distrib,← h,natCast_add,neg_add,← add_assoc,add_neg_cancel,zero_add,neg_mul]

theorem r170Ratio_sameDenom_ne (n a d : TreeN) (hd : TreeN.PathLT TreeN.zero d) (h : n ≠ a) :
    r169RatioQ n d ≠ r169RatioQ a d := by
  intro he
  have hh := congrArg (fun z : QStar => z*natCast d) he
  rw [r170Ratio_clear n d hd,r170Ratio_clear a d hd] at hh
  exact h (natCast_injective hh)

end Rootless
end LocalStar
