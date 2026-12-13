import Rootless_Global.G633HaarGeneralMarkingHolonomy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

structure r173PlaneIso (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p) where
  forward : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p
  backward : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p
  forward_mem : ∀ U, r171FrameMember p A B U → r171FrameMember p C D (forward U)
  backward_mem : ∀ U, r171FrameMember p C D U → r171FrameMember p A B (backward U)
  forward_pair : ∀ U V, r171FrameMember p A B U → r171FrameMember p A B V →
    omegaHaarCompletion_pair p (forward U) (forward V) = omegaHaarCompletion_pair p U V
  backward_pair : ∀ U V, r171FrameMember p C D U → r171FrameMember p C D V →
    omegaHaarCompletion_pair p (backward U) (backward V) = omegaHaarCompletion_pair p U V
  left_inverse : ∀ U, r171FrameMember p A B U → backward (forward U) = U
  right_inverse : ∀ U, r171FrameMember p C D U → forward (backward U) = U

def r173PlaneIso_id (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    r173PlaneIso p A B A B :=
  ⟨id,id,fun _ h => h,fun _ h => h,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def r173PlaneIso_reverse (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p)
    (T : r173PlaneIso p A B C D) : r173PlaneIso p C D A B :=
  ⟨T.backward,T.forward,T.backward_mem,T.forward_mem,T.backward_pair,T.forward_pair,T.right_inverse,T.left_inverse⟩

def r173PlaneIso_comp (p : OmegaNode TreeN.zero) (A B C D F G : OmegaHaarNamedEnergyCompletion p)
    (T : r173PlaneIso p A B C D) (S : r173PlaneIso p C D F G) : r173PlaneIso p A B F G where
  forward := fun U => S.forward (T.forward U)
  backward := fun U => T.backward (S.backward U)
  forward_mem := fun U h => S.forward_mem _ (T.forward_mem U h)
  backward_mem := fun U h => T.backward_mem _ (S.backward_mem U h)
  forward_pair := fun U V hU hV =>
    (S.forward_pair _ _ (T.forward_mem U hU) (T.forward_mem V hV)).trans (T.forward_pair U V hU hV)
  backward_pair := fun U V hU hV =>
    (T.backward_pair _ _ (S.backward_mem U hU) (S.backward_mem V hV)).trans (S.backward_pair U V hU hV)
  left_inverse := fun U h => by rw [S.left_inverse _ (T.forward_mem U h),T.left_inverse U h]
  right_inverse := fun U h => by rw [T.right_inverse _ (S.backward_mem U h),S.right_inverse U h]

theorem r173PlaneIso_injective (p : OmegaNode TreeN.zero) (A B C D : OmegaHaarNamedEnergyCompletion p)
    (T : r173PlaneIso p A B C D) (U V : OmegaHaarNamedEnergyCompletion p)
    (hU : r171FrameMember p A B U) (hV : r171FrameMember p A B V)
    (he : T.forward U=T.forward V) : U=V := by
  have h := congrArg T.backward he
  rw [T.left_inverse U hU,T.left_inverse V hV] at h
  exact h

theorem r173FrameMember_residual (p : OmegaNode TreeN.zero) (A B U : OmegaHaarNamedEnergyCompletion p)
    (a : TreeR QStar) : r171FrameMember p A B U ↔ r171FrameMember p B (r168Residual p A B a) U := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨y+a*x,x,h.trans (r169Frame_toResidual p A B a x y)⟩
  · rintro ⟨x,y,h⟩
    exact ⟨y,x + -(a*y),h.trans (r169Frame_fromResidual p A B a x y)⟩

theorem r173FrameMember_swap (p : OmegaNode TreeN.zero) (A B U : OmegaHaarNamedEnergyCompletion p) :
    r171FrameMember p A B U ↔ r171FrameMember p B A U := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨y,x,h.trans (r169Frame_swap p A B x y)⟩
  · rintro ⟨x,y,h⟩
    exact ⟨y,x,h.trans (r169Frame_swap p B A x y)⟩

def r173PlaneIso_reframe (p : OmegaNode TreeN.zero) (A B C D E F G H : OmegaHaarNamedEnergyCompletion p)
    (T : r173PlaneIso p A B C D)
    (hs : ∀ U, r171FrameMember p E F U ↔ r171FrameMember p A B U)
    (ht : ∀ U, r171FrameMember p G H U ↔ r171FrameMember p C D U) : r173PlaneIso p E F G H where
  forward := T.forward
  backward := T.backward
  forward_mem := fun U h => (ht _).mpr (T.forward_mem U ((hs _).mp h))
  backward_mem := fun U h => (hs _).mpr (T.backward_mem U ((ht _).mp h))
  forward_pair := fun U V hU hV => T.forward_pair U V ((hs _).mp hU) ((hs _).mp hV)
  backward_pair := fun U V hU hV => T.backward_pair U V ((ht _).mp hU) ((ht _).mp hV)
  left_inverse := fun U h => T.left_inverse U ((hs _).mp h)
  right_inverse := fun U h => T.right_inverse U ((ht _).mp h)

theorem r173PositiveNormer_product (u v w k l : TreeR QStar)
    (hk : (k*k)*v=u) (hl : (l*l)*w=v) : ((l*k)*(l*k))*w=u := by
  calc
    _ = (k*k)*((l*l)*w) := by simp only [mul_comm,mul_left_comm]
    _ = u := by rw [hl,hk]

theorem r173PositiveNormer_reciprocal (u v k l : TreeR QStar) (hu : u ≠ 𝟘)
    (hp : 𝟘 < k) (hq : 𝟘 < l) (hk : (k*k)*v=u) (hl : (l*l)*u=v) : l*k=𝟙 := by
  have h := r173PositiveNormer_product u v u k l hk hl
  have hs : (l*k)*(l*k) = (𝟙 : TreeR QStar)*𝟙 := by
    apply TreeR.mul_left_cancel_of_ne hu
    rw [mul_comm u ((l*k)*(l*k)),h]
    simp only [mul_one]
  exact r171PositiveSquare_unique _ _ (TreeR.mul_pos hq hp) (TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))) hs

def r173CommonFrameIso (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u v s t t' k l : TreeR QStar)
    (hB : omegaHaarCompletion_pair p B B=m) (hX : omegaHaarCompletion_pair p X X=u)
    (hY : omegaHaarCompletion_pair p Y Y=v) (hx : omegaHaarCompletion_pair p X B=𝟘)
    (hy : omegaHaarCompletion_pair p Y B=𝟘) (hs : s*m=𝟙) (ht : t*u=𝟙) (ht' : t'*v=𝟙)
    (hk : (k*k)*v=u) (hl : (l*l)*u=v) (hr : l*k=𝟙) : r173PlaneIso p B X B Y where
  forward := r169FrameTransport p B X B Y s t k
  backward := r169FrameTransport p B Y B X s t' l
  forward_mem := by
    rintro U ⟨x,y,rfl⟩
    exact ⟨x,k*y,r169FrameTransport_coordinates p B X B Y m u s t k hB hX hx hs ht x y⟩
  backward_mem := by
    rintro U ⟨x,y,rfl⟩
    exact ⟨x,l*y,r169FrameTransport_coordinates p B Y B X m v s t' l hB hY hy hs ht' x y⟩
  forward_pair := by
    rintro U V ⟨x,y,rfl⟩ ⟨a,b,rfl⟩
    exact r169FrameTransport_pair p B X B Y m u v s t k hB hX hB hY hx hy hs ht hk x y a b
  backward_pair := by
    rintro U V ⟨x,y,rfl⟩ ⟨a,b,rfl⟩
    exact r169FrameTransport_pair p B Y B X m v u s t' l hB hY hB hX hy hx hs ht' hl x y a b
  left_inverse := by
    rintro U ⟨x,y,rfl⟩
    exact r169FrameTransport_reverse p B X B Y m u v s t t' k l hB hX hB hY hx hy hs ht ht' hr x y
  right_inverse := by
    rintro U ⟨x,y,rfl⟩
    exact r169FrameTransport_reverse p B Y B X m v u s t' t l k hB hY hB hX hy hx hs ht' ht
      ((mul_comm k l).trans hr) x y

end Rootless
end LocalStar
