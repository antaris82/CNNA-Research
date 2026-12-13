import Rootless_Global.G615HaarPolarFrameTransport

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "ss" => TreeN.succ
local macro "q" a:term:max : term => `((natCast $a : QStar))
def bankRatQ (a b : TreeN) : QStar := q a * inv (q b)
local notation "R" => bankRatQ

theorem bankRat_times (a b : TreeN) : R a (ss b) * q (ss b) = q a := by
    unfold bankRatQ
    rw [mul_assoc,inv_mul_cancel' (natCast_succ_ne_zero b),mul_one]

theorem bankRat_times_scale (a b k : TreeN) : R a (ss b) * q (ss b * k) = q (a*k) := by
    rw [natCast_mul,natCast_mul,← mul_assoc,bankRat_times]

theorem bankRat_cancel {a b k : QStar} (hk : k ≠ 𝟘) (h : a*k = b*k) : a = b := by
    calc
      a = (a*k)*inv k := by rw [mul_assoc,mul_inv_cancel' hk,mul_one]
      _ = (b*k)*inv k := congrArg (fun t => t * inv k) h
      _ = b := by rw [mul_assoc,mul_inv_cancel' hk,mul_one]

theorem bankRat_rescale (a b k d : TreeN) (h : ss b*k = ss d) :
    R a (ss b) = R (a*k) (ss d) := by
    apply bankRat_cancel (natCast_succ_ne_zero d)
    calc
      _ = R a (ss b) * q (ss b*k) := congrArg (fun n => R a (ss b) * q n) h.symm
      _ = q (a*k) := bankRat_times_scale a b k
      _ = _ := (bankRat_times (a*k) d).symm

theorem bankRat_sub (a b c d : TreeN) (h : a = c+b) :
    R a d + -(R b d) = R c d := by
    unfold bankRatQ
    rw [← neg_mul,← right_distrib]
    have hn : q a + -(q b) = q c := by rw [h,natCast_add,add_assoc,add_neg_cancel,add_zero]
    rw [hn]

theorem bankRat_mulInt (a b d : TreeN) : q a * R b d = R (a*b) d := by
    unfold bankRatQ
    rw [← mul_assoc,←natCast_mul]

theorem bankRat_mul (a b c d : TreeN) :
    R a (ss b) * R c (ss d) = R (a*c) (ss b * ss d) := by
    have hk : q (ss b * ss d) ≠ 𝟘 := by
      rw [natCast_mul]
      exact mul_ne_zero' (natCast_succ_ne_zero b) (natCast_succ_ne_zero d)
    apply bankRat_cancel hk
    calc
      _ = (R a (ss b) * q (ss b)) * (R c (ss d) * q (ss d)) := by
        rw [natCast_mul]
        simp only [mul_assoc,mul_comm,mul_left_comm]
      _ = q (a*c) := by rw [bankRat_times,bankRat_times,←natCast_mul]
      _ = _ := by unfold bankRatQ; rw [mul_assoc,inv_mul_cancel' hk,mul_one]

theorem bankRat_add (a b d : TreeN) :
    R a d + R b d = R (a+b) d := by
    unfold bankRatQ
    rw [←right_distrib,←natCast_add]

theorem bankRat_one : R ((TreeN.one)) ((TreeN.one)) = (𝟙 : QStar) := by
    unfold bankRatQ
    change (natCast TreeN.one : QStar) * inv (natCast TreeN.one) = 𝟙
    rw [natCast_one,one_mul,inv_one]

theorem bankRat_two : R ((TreeN.succ (TreeN.one))) ((TreeN.one)) = (𝟙 + 𝟙 : QStar) := by
    unfold bankRatQ
    change (natCast TreeN.two : QStar) * inv (natCast TreeN.one) = 𝟙 + 𝟙
    rw [natCast_one,inv_one,mul_one]
    change (𝟙 + (𝟙 + 𝟘) : QStar) = 𝟙 + 𝟙
    rw [add_zero]

theorem bankRat_zero : R (TreeN.zero) ((TreeN.one)) = (𝟘 : QStar) := by
    unfold bankRatQ
    change (natCast TreeN.zero : QStar) * inv (natCast TreeN.one) = 𝟘
    change (𝟘 : QStar) * inv (natCast TreeN.one) = 𝟘
    exact zero_mul _

theorem bankQ_front2 : (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one))))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.one)))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := by
    calc
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := bankRat_mul ((TreeN.one)) ((TreeN.succ (TreeN.one))) ((TreeN.one)) ((TreeN.one))

theorem bankQ_front3 : (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.one)))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by
    calc
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_mul ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.one)) ((TreeN.one))

theorem bankQ_scalar4e : (R ((TreeN.one)) ((TreeN.one))) + - (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by rw [show R ((TreeN.one)) ((TreeN.one)) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) from bankRat_rescale ((TreeN.one)) (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) rfl

theorem bankQ_scalar4two : (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) + - (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by rw [show R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) from bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl]
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_sub ((TreeN.succ (TreeN.one))) ((TreeN.one)) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) rfl

theorem bankQ_scalar4one : (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one))))) + - (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by rw [show R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) from bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) rfl
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := (bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl).symm

private theorem bankNatTmp1 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one))))) = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.one)) ((TreeN.succ (TreeN.one)))

theorem bankQ_scalar1e : (R ((TreeN.one)) ((TreeN.one))) + - ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) := by
    calc
      _ = R ((TreeN.one)) ((TreeN.one)) + - R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) := by simp only [bankNatTmp1]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one)))) + - R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) := by rw [show R ((TreeN.one)) ((TreeN.one)) = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one)))) from bankRat_rescale ((TreeN.one)) (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) rfl]
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) rfl

private theorem bankNatTmp2 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := (bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl).symm

theorem bankQ_alpha : (R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) + - ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))))) = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := by simp only [bankNatTmp2]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) + - R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by rw [show R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) from bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) rfl
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := (bankRat_rescale ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl).symm

private theorem bankNatTmp3 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) := (bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) rfl).symm

theorem bankQ_betaPrep : (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one))))) + ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) := by
    calc
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) + R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) := by simp only [bankNatTmp3]
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) := bankRat_add ((TreeN.one)) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one))))

private theorem bankNatTmp4 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := (bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl).symm

theorem bankQ_beta : (R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one))))) + - ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.one))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := by simp only [bankNatTmp4]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := by rw [show R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) from bankRat_rescale ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) rfl]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) rfl
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.one))) := (bankRat_rescale ((TreeN.one)) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) rfl).symm

private theorem bankNatTmp5 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.one))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one))))
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.one))) := (bankRat_rescale ((TreeN.one)) ((TreeN.one)) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) rfl).symm

theorem bankQ_gamma : (R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) + - ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.one))) := by simp only [bankNatTmp5]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) + - R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by rw [show R ((TreeN.one)) ((TreeN.succ (TreeN.one))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) from bankRat_rescale ((TreeN.one)) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) rfl]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) rfl

private theorem bankNatTmp6 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one))))
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) := (bankRat_rescale ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.one)) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) rfl).symm

private theorem bankNatTmp7 : ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) * (R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) * R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))) := by simp only [bankNatTmp6]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))))))))))))))) := bankRat_mul ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := (bankRat_rescale ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))))))))))))))))) rfl).symm

theorem bankQ_innerB : (((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) * (R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))))))) + - (R ((TreeN.one)) ((TreeN.succ (TreeN.one)))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.one))) := by simp only [bankNatTmp7]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) + - R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by rw [show R ((TreeN.one)) ((TreeN.succ (TreeN.one))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) from bankRat_rescale ((TreeN.one)) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) rfl]
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) rfl

private theorem bankNatTmp8 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one))))
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) := (bankRat_rescale ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.one)) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.one)))) rfl).symm

private theorem bankNatTmp9 : ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) * R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := by simp only [bankNatTmp8]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := bankRat_mul ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.one))))

theorem bankQ_innerE : (((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) * (R ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))) + - (R ((TreeN.one)) ((TreeN.one))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) + - R ((TreeN.one)) ((TreeN.one)) := by simp only [bankNatTmp9]
      _ = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) + - R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by rw [show R ((TreeN.one)) ((TreeN.one)) = R ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) from bankRat_rescale ((TreeN.one)) (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) rfl]
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := bankRat_sub ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) rfl

private theorem bankNatTmp10 : (R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := by
    calc
      _ = R ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := bankRat_mul ((TreeN.succ (TreeN.one))) (TreeN.zero) ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) := (bankRat_rescale ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.succ (TreeN.one))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) rfl).symm

private theorem bankNatTmp11 : ((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.one)))) = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by
    calc
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))) * R ((TreeN.one)) ((TreeN.succ (TreeN.one))) := by simp only [bankNatTmp10]
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := bankRat_mul ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.one)))) ((TreeN.one)) ((TreeN.one))

theorem bankQ_endpoint : (((R ((TreeN.succ (TreeN.one))) ((TreeN.one))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))))) * (R ((TreeN.one)) ((TreeN.succ (TreeN.one))))) + - (R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))))) = R (TreeN.zero) ((TreeN.one)) := by
    calc
      _ = R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) + - R ((TreeN.one)) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := by simp only [bankNatTmp11]
      _ = R (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) := bankRat_sub ((TreeN.one)) ((TreeN.one)) (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) rfl
      _ = R (TreeN.zero) ((TreeN.one)) := (bankRat_rescale (TreeN.zero) (TreeN.zero) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))) ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))) rfl).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.bankQ_front2
#print axioms LocalStar.Rootless.bankQ_front3
#print axioms LocalStar.Rootless.bankQ_alpha
#print axioms LocalStar.Rootless.bankQ_beta
#print axioms LocalStar.Rootless.bankQ_gamma
#print axioms LocalStar.Rootless.bankQ_innerB
#print axioms LocalStar.Rootless.bankQ_innerE
#print axioms LocalStar.Rootless.bankQ_endpoint

