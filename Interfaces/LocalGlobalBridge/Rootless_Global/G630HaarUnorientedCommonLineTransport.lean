import Rootless_Global.G629HaarRectangleScalarObstruction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r172FixedPairIsometry (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  (∀ x y, r171FrameMember p B Y (T (r169Frame p B X x y))) ∧
  T B = B ∧
  (∀ x y s t : TreeR QStar,
    omegaHaarCompletion_pair p (T (r169Frame p B X x y)) (T (r169Frame p B X s t)) =
      omegaHaarCompletion_pair p (r169Frame p B X x y) (r169Frame p B X s t))

theorem r172FixedPairIsometry_of_intersection (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hT : r171IntersectionIsometry p B X Y T) : r172FixedPairIsometry p B X Y T := by
  obtain ⟨hr,hfix,hpair,_⟩ := hT
  exact ⟨hr,hfix B ⟨⟨𝟙,𝟘,(r169Frame_first p B X).symm⟩,⟨𝟙,𝟘,(r169Frame_first p B Y).symm⟩⟩,hpair⟩

theorem r172FixedPairIsometry_coordinates (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u v : TreeR QStar) (hm : m ≠ 𝟘) (hu : u ≠ 𝟘) (hv : v ≠ 𝟘)
    (hB : omegaHaarCompletion_pair p B B=m) (hX : omegaHaarCompletion_pair p X X=u)
    (hY : omegaHaarCompletion_pair p Y Y=v) (hXB : omegaHaarCompletion_pair p X B=𝟘)
    (hYB : omegaHaarCompletion_pair p Y B=𝟘)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hT : r172FixedPairIsometry p B X Y T) :
    ∃ k : TreeR QStar, (k*k)*v=u ∧ ∀ x y : TreeR QStar,
      T (r169Frame p B X x y) = r169Frame p B Y x (k*y) := by
  obtain ⟨hr,hfix,hpair⟩ := hT
  obtain ⟨i,k,himg⟩ := hr 𝟘 𝟙
  rw [r169Frame_second] at himg
  have h0 := hpair 𝟘 𝟙 𝟙 𝟘
  rw [r169Frame_second,r169Frame_first,hfix,himg,r169Frame_pair_left,hB,hYB,mul_zero,add_zero,hXB] at h0
  rw [mul_comm i m] at h0
  have hi := TreeR.eq_zero_of_mul_eq_zero_of_ne hm h0
  rw [hi] at himg
  have hnorm := hpair 𝟘 𝟙 𝟘 𝟙
  rw [r169Frame_second,himg,r169Frame_pair p B Y m v hB hY hYB,hX] at hnorm
  simp only [mul_zero,zero_add] at hnorm
  have hk2 : (k*k)*v=u := (mul_comm _ _).trans hnorm
  have hk : k ≠ 𝟘 := by
    intro he
    rw [he,zero_mul,zero_mul] at hk2
    exact hu hk2.symm
  refine ⟨k,hk2,?_⟩
  intro x y
  obtain ⟨s,t,ht⟩ := hr x y
  have h1 := hpair x y 𝟙 𝟘
  rw [r169Frame_first,hfix,ht,r169Frame_pair_left,hB,hYB,mul_zero,add_zero,
    r169Frame_pair_left,hB,hXB,mul_zero,add_zero,mul_comm s m,mul_comm x m] at h1
  have hs := TreeR.mul_left_cancel_of_ne hm h1
  have h2 := hpair x y 𝟘 𝟙
  rw [r169Frame_second,himg,ht,r169Frame_pair p B Y m v hB hY hYB,r169Frame_pair_left,
    (omegaHaarCompletion_pair_comm p B X).trans hXB,hX] at h2
  simp only [mul_zero,zero_add] at h2
  have h3 : (v*k)*t = (v*k)*(k*y) := calc
    _ = v*(t*k) := by simp only [mul_comm,mul_left_comm]
    _ = y*u := h2
    _ = (v*k)*(k*y) := by rw [← hk2]; simp only [mul_comm,mul_left_comm]
  have ht' := TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hv hk) h3
  rw [ht,hs,ht']

theorem r172ModeChange_coordinates (p : OmegaNode TreeN.zero) (A B D : OmegaHaarNamedEnergyCompletion p)
    (a z m u v : TreeR QStar) (hm : m ≠ 𝟘) (hu : u ≠ 𝟘) (hv : v ≠ 𝟘)
    (hB : omegaHaarCompletion_pair p B B=m)
    (hX : omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p A B a)=u)
    (hY : omegaHaarCompletion_pair p (r168Residual p D B z) (r168Residual p D B z)=v)
    (hXB : omegaHaarCompletion_pair p (r168Residual p A B a) B=𝟘)
    (hYB : omegaHaarCompletion_pair p (r168Residual p D B z) B=𝟘)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hT : r172FixedPairIsometry p B (r168Residual p A B a) (r168Residual p D B z) T) :
    ∃ k : TreeR QStar, (k*k)*v=u ∧ ∀ x y : TreeR QStar,
      T (r169Frame p A B x y) = r169Frame p D B (k*x) (y+a*x + -(z*(k*x))) := by
  obtain ⟨k,hk,hcoord⟩ := r172FixedPairIsometry_coordinates p B _ _ m u v hm hu hv hB hX hY hXB hYB T hT
  refine ⟨k,hk,?_⟩
  intro x y
  rw [r169Frame_toResidual p A B a x y,hcoord,r169Frame_fromResidual]

end Rootless
end LocalStar
