import Rootless_Global.G611HaarDiagonalShellFrames

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r168Complement_product_iff (l k : TreeR QStar) :
    (𝟙 + -l)*(𝟙 + -k) = l*k ↔ l+k = 𝟙 := by
  have he : (𝟙 + -l)*(𝟙 + -k) = (𝟙 + -(l+k)) + l*k := by
    rw [right_distrib,one_mul,left_distrib,mul_one,neg_mul_neg,← add_assoc,add_assoc 𝟙 (-k) (-l),add_comm (-k) (-l),← neg_add]
  rw [he]
  constructor
  · intro h
    have hz : 𝟙 + -(l+k) = 𝟘 := CRing.add_right_cancel (h.trans (zero_add (l*k)).symm)
    exact (CRing.eq_of_add_neg_eq_zero hz).symm
  · intro h
    rw [h,add_neg_cancel,zero_add]

theorem r168Conformal_crossProduct_iff (a m z h : TreeR QStar)
    (ha : a ≠ 𝟘) (hz : z ≠ 𝟘) (hh : h ≠ 𝟘) :
    (h*h)*((a*(𝟙 + -(a*m)))*(z*(𝟙 + -(m*z)))) =
      (a*(h*z))*(a*(h*z))*(m*m) ↔ a*m+m*z = 𝟙 := by
  have hL : (h*h)*((a*(𝟙 + -(a*m)))*(z*(𝟙 + -(m*z)))) =
      (a*z*(h*h))*((𝟙 + -(a*m))*(𝟙 + -(m*z))) := by
    simp only [mul_comm,mul_left_comm,mul_assoc]
  have hR : (a*(h*z))*(a*(h*z))*(m*m) = (a*z*(h*h))*((a*m)*(m*z)) := by
    simp only [mul_comm,mul_left_comm]
  rw [hL,hR]
  have hn : a*z*(h*h) ≠ 𝟘 := TreeR.mul_ne_zero' (TreeR.mul_ne_zero' ha hz) (TreeR.mul_ne_zero' hh hh)
  constructor
  · intro hEq
    exact (r168Complement_product_iff (a*m) (m*z)).mp (TreeR.mul_left_cancel_of_ne hn hEq)
  · intro hEq
    exact congrArg (fun t => (a*z*(h*h))*t) ((r168Complement_product_iff (a*m) (m*z)).mpr hEq)

def r168DiagonalProjection (p : OmegaNode TreeN.zero) (C Y : OmegaHaarNamedEnergyCompletion p)
    (s t : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :=
  omegaHaarCompletion_add p
    (omegaHaarCompletion_scale p (s*omegaHaarCompletion_pair p U C) C)
    (omegaHaarCompletion_scale p (t*omegaHaarCompletion_pair p U Y) Y)

theorem r168DiagonalProjection_first (p : OmegaNode TreeN.zero) (B C Y : OmegaHaarNamedEnergyCompletion p)
    (s t h : TreeR QStar) (hBC : omegaHaarCompletion_pair p B C = h) (hBY : omegaHaarCompletion_pair p B Y = 𝟘) :
    r168DiagonalProjection p C Y s t B = omegaHaarCompletion_scale p (s*h) C := by
  unfold r168DiagonalProjection
  rw [hBC,hBY,mul_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem r168DiagonalProjection_second (p : OmegaNode TreeN.zero) (X C Y : OmegaHaarNamedEnergyCompletion p)
    (s t k : TreeR QStar) (hXC : omegaHaarCompletion_pair p X C = 𝟘) (hXY : omegaHaarCompletion_pair p X Y = k) :
    r168DiagonalProjection p C Y s t X = omegaHaarCompletion_scale p (t*k) Y := by
  unfold r168DiagonalProjection
  rw [hXC,hXY,mul_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem r168DiagonalProjection_pair_first (p : OmegaNode TreeN.zero) (C Y U : OmegaHaarNamedEnergyCompletion p)
    (s t : TreeR QStar) (hs : s*omegaHaarCompletion_pair p C C = 𝟙) (ho : omegaHaarCompletion_pair p Y C = 𝟘) :
    omegaHaarCompletion_pair p (r168DiagonalProjection p C Y s t U) C = omegaHaarCompletion_pair p U C := by
  unfold r168DiagonalProjection
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    ho,mul_zero,add_zero,mul_right_comm s (omegaHaarCompletion_pair p U C),hs,one_mul]

theorem r168DiagonalProjection_pair_second (p : OmegaNode TreeN.zero) (C Y U : OmegaHaarNamedEnergyCompletion p)
    (s t : TreeR QStar) (ht : t*omegaHaarCompletion_pair p Y Y = 𝟙) (ho : omegaHaarCompletion_pair p C Y = 𝟘) :
    omegaHaarCompletion_pair p (r168DiagonalProjection p C Y s t U) Y = omegaHaarCompletion_pair p U Y := by
  unfold r168DiagonalProjection
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    ho,mul_zero,zero_add,mul_right_comm t (omegaHaarCompletion_pair p U Y),ht,one_mul]

theorem r168DiagonalGain_clearing (m n u s t h k : TreeR QStar)
    (hm : m ≠ 𝟘) (hn : n ≠ 𝟘) (hs : s*m = 𝟙) (ht : t*n = 𝟙) :
    (s*h)*h*u = (t*k)*k*m ↔ (h*h)*(u*n) = (k*k)*(m*m) := by
  have hL : (m*n)*((s*h)*h*u) = (h*h)*(u*n) := by
    calc
      _ = (s*m)*((h*h)*(u*n)) := by simp only [mul_comm,mul_left_comm]
      _ = _ := by rw [hs,one_mul]
  have hR : (m*n)*((t*k)*k*m) = (k*k)*(m*m) := by
    calc
      _ = (t*n)*((k*k)*(m*m)) := by simp only [mul_comm,mul_left_comm]
      _ = _ := by rw [ht,one_mul]
  constructor
  · intro he
    exact hL.symm.trans ((congrArg (fun x => (m*n)*x) he).trans hR)
  · intro he
    exact TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hm hn) (hL.trans (he.trans hR.symm))

theorem r168DiagonalGain_iff (p : OmegaNode TreeN.zero) (B X C Y : OmegaHaarNamedEnergyCompletion p)
    (a m z h s t : TreeR QStar)
    (ha : a ≠ 𝟘) (hz : z ≠ 𝟘) (hh : h ≠ 𝟘) (hm : m ≠ 𝟘) (hn : z*(𝟙 + -(m*z)) ≠ 𝟘)
    (hs : s*m = 𝟙) (ht : t*(z*(𝟙 + -(m*z))) = 𝟙)
    (hB : omegaHaarCompletion_pair p B B = m) (hX : omegaHaarCompletion_pair p X X = a*(𝟙 + -(a*m)))
    (hC : omegaHaarCompletion_pair p C C = m) (hY : omegaHaarCompletion_pair p Y Y = z*(𝟙 + -(m*z)))
    (hBC : omegaHaarCompletion_pair p B C = h) (hBY : omegaHaarCompletion_pair p B Y = 𝟘)
    (hXC : omegaHaarCompletion_pair p X C = 𝟘) (hXY : omegaHaarCompletion_pair p X Y = -(a*(h*z))) :
    let PB := r168DiagonalProjection p C Y s t B
    let PX := r168DiagonalProjection p C Y s t X
    omegaHaarCompletion_pair p PB PB * omegaHaarCompletion_pair p X X =
      omegaHaarCompletion_pair p PX PX * omegaHaarCompletion_pair p B B ↔ a*m+m*z = 𝟙 := by
  dsimp only
  rw [r168DiagonalProjection_first p B C Y s t h hBC hBY,
    r168DiagonalProjection_second p X C Y s t (-(a*(h*z))) hXC hXY,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hC,hY,hB,hX]
  have hL : (s*h)*((s*h)*m) = (s*h)*h := by
    rw [mul_right_comm s h m,hs,one_mul]
  have hR : (t*(-(a*(h*z))))*((t*(-(a*(h*z))))*(z*(𝟙 + -(m*z)))) = (t*(a*(h*z)))*(a*(h*z)) := by
    rw [mul_right_comm t (-(a*(h*z))) (z*(𝟙 + -(m*z))),ht,one_mul,mul_neg t (a*(h*z)),neg_mul_neg]
  rw [hL,hR,r168DiagonalGain_clearing m (z*(𝟙 + -(m*z))) (a*(𝟙 + -(a*m))) s t h (a*(h*z)) hm hn hs ht]
  exact r168Conformal_crossProduct_iff a m z h ha hz hh

end Rootless
end LocalStar
