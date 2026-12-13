import Rootless_Global.G618HaarMarkingRectangle

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r169RatioQ (n d : TreeN) : QStar := natCast n * inv (natCast d)

theorem r169RationalRectangle_gapQ :
    (r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))*((r168WeightQ TreeN.one) + -((r168WeightQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))*(r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))) ≠
      (r168WeightQ TreeN.one) + -((r168WeightQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))*(r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))) := by
  have h1 : (r168WeightQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))*(r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))) = r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))) := by
    unfold r169RatioQ
    rw [← mul_assoc,r168WeightQ_mul_count] <;> rfl
  have h21 : (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))) * natCast (TreeN.succ (TreeN.succ TreeN.one)) := by
    rw [← natCast_mul] <;> rfl
  have h2 : (r168WeightQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))*(r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))) = r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))) := by
    unfold r169RatioQ
    rw [h21,← mul_assoc,← mul_assoc,r168WeightQ_mul_count,← natCast_mul] <;> rfl
  rw [h1,h2]
  intro h
  have key : ∀ (a b : TreeN), r169RatioQ a (TreeN.succ b) * natCast (TreeN.succ b) = natCast a := by
    intro a b
    unfold r169RatioQ
    rw [mul_assoc,inv_mul_cancel' (natCast_succ_ne_zero b),mul_one]
  have n16a : natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))) = natCast (TreeN.succ TreeN.one) * natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))) := by
    rw [← natCast_mul]; rfl
  have n16b : natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))) * natCast (TreeN.succ TreeN.one) := by
    rw [← natCast_mul]; rfl
  have hW : r168WeightQ TreeN.one * natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))) := by
    rw [n16a,← mul_assoc,r168WeightQ_mul_count,natCast_one,one_mul]
  have hR68 : r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))) * natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))) := by
    rw [n16b,← mul_assoc,key,← natCast_mul]; rfl
  have hx : r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))) * natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))) := key _ _
  have hR1816 : r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))) * natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))) := key _ _
  have h' := congrArg (fun z => z * (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))) * natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))) h
  have hswap : ∀ (x y u w : QStar), (x*y)*(u*w) = (x*u)*(y*w) := fun x y u w => by
    simp only [mul_comm,mul_left_comm]
  rw [hswap,hx,right_distrib,neg_mul,hW,hR68] at h'
  rw [mul_comm (natCast (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))) (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))),← mul_assoc,right_distrib,neg_mul,hW,hR1816] at h'
  rw [left_distrib,right_distrib,mul_neg,neg_mul,← natCast_mul,← natCast_mul,← natCast_mul,← natCast_mul] at h'
  have hfin : ∀ (a b c d : QStar), a + -b = c + -d → a + d = c + b := by
    intro a b c d e
    calc a + d = (a + -b) + (b + d) := by rw [add_assoc,← add_assoc (-b) b d,neg_add_cancel,zero_add]
      _ = (c + -d) + (b + d) := by rw [e]
      _ = c + b := by rw [add_comm b d,← add_assoc,add_assoc c (-d) d,neg_add_cancel,add_zero]
  have h3 := hfin _ _ _ _ h'
  rw [← natCast_add,← natCast_add] at h3
  exact absurd (natCast_injective h3) (by decide +kernel)

theorem r169RationalRectangle_nonflat (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs) (hv : InL c cs) (hz : InL c es)
    (h1 : countL cs = TreeN.one) (h6 : countL es = (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))
    (h1' : countL ds = TreeN.one) (h25 : countL fs = (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))))))))))) :
    r169RectanglePathLR p v c cs es ds fs (TreeR.ofQ (r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))) (TreeR.ofQ (r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))) (r165ShellMode p v c cs) ≠
      r169RectanglePathRL p v c cs es ds fs (TreeR.ofQ (r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))) (TreeR.ofQ (r169RatioQ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))))))))))))))))) (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))))))))))))) (r165ShellMode p v c cs) := by
  refine r169Rectangle_nonflat_of_gap p v c cs es ds fs _ _ _ _ hc he hd hf hv hz ?_ ?_ ?_ ?_ ?_
  · rw [h1]; exact TreeN.zero_lt_succ _
  · rw [h6]; exact TreeN.zero_lt_succ _
  · rw [h1']; exact TreeN.zero_lt_succ _
  · rw [h25]; exact TreeN.zero_lt_succ _
  · rw [r168MarkedWeight_real,r168MarkedWeight_real,h1,h6]
    simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add]
    intro h
    exact r169RationalRectangle_gapQ (TreeR.ofQ_injective h)

end Rootless
end LocalStar
