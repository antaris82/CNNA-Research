import Rootless_Global.G614MarkedShellConformalTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r169Frame (p : OmegaNode TreeN.zero) (B X : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :=
  omegaHaarCompletion_add p (omegaHaarCompletion_scale p x B) (omegaHaarCompletion_scale p y X)

theorem r169Frame_pair_right (p : OmegaNode TreeN.zero) (B X V : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :
    omegaHaarCompletion_pair p V (r169Frame p B X x y) =
      x*omegaHaarCompletion_pair p V B + y*omegaHaarCompletion_pair p V X := by
  unfold r169Frame
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]

theorem r169Frame_pair_left (p : OmegaNode TreeN.zero) (B X V : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :
    omegaHaarCompletion_pair p (r169Frame p B X x y) V =
      x*omegaHaarCompletion_pair p B V + y*omegaHaarCompletion_pair p X V := by
  unfold r169Frame
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left]

theorem r169Frame_pair (p : OmegaNode TreeN.zero) (B X : OmegaHaarNamedEnergyCompletion p)
    (m u : TreeR QStar) (hB : omegaHaarCompletion_pair p B B = m) (hX : omegaHaarCompletion_pair p X X = u)
    (ho : omegaHaarCompletion_pair p X B = 𝟘) (x y s t : TreeR QStar) :
    omegaHaarCompletion_pair p (r169Frame p B X x y) (r169Frame p B X s t) = m*(x*s)+u*(y*t) := by
  have ho' := (omegaHaarCompletion_pair_comm p B X).trans ho
  rw [r169Frame_pair_left]
  simp only [r169Frame_pair_right,hB,hX,ho,ho',mul_zero,add_zero,zero_add]
  simp only [mul_comm,mul_left_comm]

theorem r169Frame_first (p : OmegaNode TreeN.zero) (B X : OmegaHaarNamedEnergyCompletion p) : r169Frame p B X 𝟙 𝟘 = B := by
  unfold r169Frame
  rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem r169Frame_second (p : OmegaNode TreeN.zero) (B X : OmegaHaarNamedEnergyCompletion p) : r169Frame p B X 𝟘 𝟙 = X := by
  unfold r169Frame
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]

theorem r169Frame_injective (p : OmegaNode TreeN.zero) (B X : OmegaHaarNamedEnergyCompletion p)
    (m u : TreeR QStar) (hm : m ≠ 𝟘) (hu : u ≠ 𝟘)
    (hB : omegaHaarCompletion_pair p B B = m) (hX : omegaHaarCompletion_pair p X X = u)
    (ho : omegaHaarCompletion_pair p X B = 𝟘) (x y s t : TreeR QStar)
    (he : r169Frame p B X x y = r169Frame p B X s t) : x=s ∧ y=t := by
  have h1 := congrArg (fun V => omegaHaarCompletion_pair p V B) he
  simp only [r169Frame_pair_left,hB,ho,mul_zero,add_zero] at h1
  rw [mul_comm x m,mul_comm s m] at h1
  have h2 := congrArg (fun V => omegaHaarCompletion_pair p V X) he
  have ho' := (omegaHaarCompletion_pair_comm p B X).trans ho
  simp only [r169Frame_pair_left,hX,ho',mul_zero,zero_add] at h2
  rw [mul_comm y u,mul_comm t u] at h2
  exact ⟨TreeR.mul_left_cancel_of_ne hm h1,TreeR.mul_left_cancel_of_ne hu h2⟩

def r169FrameTransport (p : OmegaNode TreeN.zero) (B X C Y : OmegaHaarNamedEnergyCompletion p)
    (s t k : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :=
  r169Frame p C Y (s*omegaHaarCompletion_pair p U B) (k*(t*omegaHaarCompletion_pair p U X))

theorem r169FrameTransport_coordinates (p : OmegaNode TreeN.zero) (B X C Y : OmegaHaarNamedEnergyCompletion p)
    (m u s t k : TreeR QStar) (hB : omegaHaarCompletion_pair p B B = m) (hX : omegaHaarCompletion_pair p X X = u)
    (ho : omegaHaarCompletion_pair p X B = 𝟘) (hs : s*m=𝟙) (ht : t*u=𝟙) (x y : TreeR QStar) :
    r169FrameTransport p B X C Y s t k (r169Frame p B X x y) = r169Frame p C Y x (k*y) := by
  have ho' := (omegaHaarCompletion_pair_comm p B X).trans ho
  unfold r169FrameTransport
  simp only [r169Frame_pair_left,hB,hX,ho,ho',mul_zero,add_zero,zero_add]
  rw [mul_left_comm s x m,hs,mul_one,mul_left_comm t y u,ht,mul_one]
theorem r169FrameTransport_pair (p : OmegaNode TreeN.zero) (B X C Y : OmegaHaarNamedEnergyCompletion p)
    (m u v s t k : TreeR QStar) (hB : omegaHaarCompletion_pair p B B = m) (hX : omegaHaarCompletion_pair p X X = u)
    (hC : omegaHaarCompletion_pair p C C = m) (hY : omegaHaarCompletion_pair p Y Y = v)
    (ho : omegaHaarCompletion_pair p X B = 𝟘) (ho' : omegaHaarCompletion_pair p Y C = 𝟘)
    (hs : s*m=𝟙) (ht : t*u=𝟙) (hk : (k*k)*v=u) (x y z w : TreeR QStar) :
    omegaHaarCompletion_pair p
      (r169FrameTransport p B X C Y s t k (r169Frame p B X x y))
      (r169FrameTransport p B X C Y s t k (r169Frame p B X z w)) =
      omegaHaarCompletion_pair p (r169Frame p B X x y) (r169Frame p B X z w) := by
  rw [r169FrameTransport_coordinates p B X C Y m u s t k hB hX ho hs ht,
    r169FrameTransport_coordinates p B X C Y m u s t k hB hX ho hs ht,
    r169Frame_pair p C Y m v hC hY ho',r169Frame_pair p B X m u hB hX ho]
  have he : v*((k*y)*(k*w)) = ((k*k)*v)*(y*w) := by simp only [mul_comm,mul_left_comm]
  rw [he,hk]

theorem r169FrameTransport_reverse (p : OmegaNode TreeN.zero) (B X C Y : OmegaHaarNamedEnergyCompletion p)
    (m u v s t t' k l : TreeR QStar) (hB : omegaHaarCompletion_pair p B B = m) (hX : omegaHaarCompletion_pair p X X = u)
    (hC : omegaHaarCompletion_pair p C C = m) (hY : omegaHaarCompletion_pair p Y Y = v)
    (ho : omegaHaarCompletion_pair p X B = 𝟘) (ho' : omegaHaarCompletion_pair p Y C = 𝟘)
    (hs : s*m=𝟙) (ht : t*u=𝟙) (ht' : t'*v=𝟙) (hk : l*k=𝟙) (x y : TreeR QStar) :
    r169FrameTransport p C Y B X s t' l (r169FrameTransport p B X C Y s t k (r169Frame p B X x y)) = r169Frame p B X x y := by
  rw [r169FrameTransport_coordinates p B X C Y m u s t k hB hX ho hs ht,
    r169FrameTransport_coordinates p C Y B X m v s t' l hC hY ho' hs ht',← mul_assoc,hk,one_mul]

theorem r169Projection_factorization (p : OmegaNode TreeN.zero) (B X C Y : OmegaHaarNamedEnergyCompletion p)
    (s t h k : TreeR QStar) (hBC : omegaHaarCompletion_pair p B C=h) (hBY : omegaHaarCompletion_pair p B Y=𝟘)
    (hXC : omegaHaarCompletion_pair p X C=𝟘) (hXY : omegaHaarCompletion_pair p X Y=k) (x y : TreeR QStar) :
    r168DiagonalProjection p C Y s t (r169Frame p B X x y) = r169Frame p C Y ((s*h)*x) ((t*k)*y) := by
  unfold r168DiagonalProjection
  simp only [r169Frame_pair_left,hBC,hBY,hXC,hXY,mul_zero,add_zero,zero_add]
  unfold r169Frame
  rw [← mul_assoc s x h,mul_right_comm s x h,← mul_assoc t y k,mul_right_comm t y k]

theorem r169Frame_commonPolar (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u s t t' h k g : TreeR QStar) (hB : omegaHaarCompletion_pair p B B=m)
    (hX : omegaHaarCompletion_pair p X X=u)
    (hXB : omegaHaarCompletion_pair p X B=𝟘) (hYB : omegaHaarCompletion_pair p Y B=𝟘)
    (hXY : omegaHaarCompletion_pair p X Y=h) (hs : s*m=𝟙) (ht : t*u=𝟙)
    (hg : k*g=t'*h) (x y : TreeR QStar) :
    r168DiagonalProjection p B Y s t' (r169Frame p B X x y) =
      r169FrameTransport p B X B Y s t k (r169Frame p B X x (g*y)) := by
  have hBY := (omegaHaarCompletion_pair_comm p B Y).trans hYB
  rw [r169Projection_factorization p B X B Y s t' m h hB hBY hXB hXY,
    r169FrameTransport_coordinates p B X B Y m u s t k hB hX hXB hs ht,hs,one_mul,← mul_assoc,hg]
theorem r169FramePolar_factorization (p : OmegaNode TreeN.zero) (B X C Y : OmegaHaarNamedEnergyCompletion p)
    (m u s t s' t' h l k g : TreeR QStar) (hB : omegaHaarCompletion_pair p B B=m) (hX : omegaHaarCompletion_pair p X X=u)
    (ho : omegaHaarCompletion_pair p X B=𝟘) (hBC : omegaHaarCompletion_pair p B C=h)
    (hBY : omegaHaarCompletion_pair p B Y=𝟘) (hXC : omegaHaarCompletion_pair p X C=𝟘) (hXY : omegaHaarCompletion_pair p X Y=l)
    (hs : s*m=𝟙) (ht : t*u=𝟙) (hg : k*g=t'*l) (x y : TreeR QStar) :
    r168DiagonalProjection p C Y s' t' (r169Frame p B X x y) =
      r169FrameTransport p B X C Y s t k (r169Frame p B X ((s'*h)*x) (g*y)) := by
  rw [r169Projection_factorization p B X C Y s' t' h l hBC hBY hXC hXY,
    r169FrameTransport_coordinates p B X C Y m u s t k hB hX ho hs ht,← mul_assoc,hg]

end Rootless
end LocalStar
