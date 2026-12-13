import Rootless_Global.G625HaarCommonLine

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r171Positive_ne_zero (x : TreeR QStar) (h : 𝟘 < x) : x ≠ 𝟘 := by
  intro he
  rw [he] at h
  exact TreeR.lt_irrefl _ h

theorem r171PositiveSquare_unique (x y : TreeR QStar) (hx : 𝟘 < x) (hy : 𝟘 < y)
    (h : x*x=y*y) : x=y := by
  apply TreeR.le_antisymm
  · apply TreeR.le_of_not_lt
    intro hlt
    have h1 := TreeR.mul_lt_mul_of_pos_left hy hlt
    have h2 := TreeR.mul_lt_mul_of_pos_left hx hlt
    rw [mul_comm y x] at h1
    have hh := TreeR.lt_trans h1 h2
    rw [h] at hh
    exact TreeR.lt_irrefl _ hh
  · apply TreeR.le_of_not_lt
    intro hlt
    have h1 := TreeR.mul_lt_mul_of_pos_left hx hlt
    have h2 := TreeR.mul_lt_mul_of_pos_left hy hlt
    rw [mul_comm x y] at h1
    have hh := TreeR.lt_trans h1 h2
    rw [h] at hh
    exact TreeR.lt_irrefl _ hh

def r171FixingIsometry (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  (∀ x y, r171FrameMember p B Y (T (r169Frame p B X x y))) ∧
  T B = B ∧
  (∀ x y s t : TreeR QStar,
    omegaHaarCompletion_pair p (T (r169Frame p B X x y)) (T (r169Frame p B X s t)) =
      omegaHaarCompletion_pair p (r169Frame p B X x y) (r169Frame p B X s t)) ∧
  (∃ i j : TreeR QStar, 𝟘 < j ∧ T X = r169Frame p B Y i j)

theorem r171FixingIsometry_unique (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u v k : TreeR QStar) (hm : m ≠ 𝟘) (hv : v ≠ 𝟘) (hk : 𝟘 < k) (hk2 : (k*k)*v=u)
    (hB : omegaHaarCompletion_pair p B B=m) (hX : omegaHaarCompletion_pair p X X=u)
    (hY : omegaHaarCompletion_pair p Y Y=v) (hXB : omegaHaarCompletion_pair p X B=𝟘)
    (hYB : omegaHaarCompletion_pair p Y B=𝟘)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hT : r171FixingIsometry p B X Y T) (x y : TreeR QStar) :
    T (r169Frame p B X x y) = r169Frame p B Y x (k*y) := by
  obtain ⟨hr,hfix,hpair,i,j,hj,himg⟩ := hT
  have h0 := hpair 𝟘 𝟙 𝟙 𝟘
  rw [r169Frame_second,r169Frame_first,hfix,himg,r169Frame_pair_left,hB,hYB,mul_zero,add_zero,hXB] at h0
  rw [mul_comm i m] at h0
  have hi := TreeR.eq_zero_of_mul_eq_zero_of_ne hm h0
  rw [hi] at himg
  have hnorm := hpair 𝟘 𝟙 𝟘 𝟙
  rw [r169Frame_second,himg,r169Frame_pair p B Y m v hB hY hYB,hX] at hnorm
  simp only [mul_zero,zero_add] at hnorm
  have hsq : j*j=k*k := by
    apply TreeR.mul_left_cancel_of_ne hv
    calc v*(j*j) = u := hnorm
      _ = (k*k)*v := hk2.symm
      _ = v*(k*k) := mul_comm _ _
  have hjeq := r171PositiveSquare_unique j k hj hk hsq
  rw [hjeq] at himg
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
  have ht' := TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hv (r171Positive_ne_zero k hk)) h3
  rw [ht,hs,ht']

theorem r171FrameTransport_fixes_line (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u s t k : TreeR QStar) (hB : omegaHaarCompletion_pair p B B=m)
    (hX : omegaHaarCompletion_pair p X X=u) (ho : omegaHaarCompletion_pair p X B=𝟘)
    (hs : s*m=𝟙) (ht : t*u=𝟙) (x : TreeR QStar) :
    r169FrameTransport p B X B Y s t k (omegaHaarCompletion_scale p x B) = omegaHaarCompletion_scale p x B := by
  have h := r169FrameTransport_coordinates p B X B Y m u s t k hB hX ho hs ht x 𝟘
  simp only [mul_zero] at h
  unfold r169Frame at h
  simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero] at h
  exact h

theorem r171FrameTransport_characterization (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u v s t k : TreeR QStar) (hm : m ≠ 𝟘) (hv : v ≠ 𝟘) (hk : 𝟘 < k) (hk2 : (k*k)*v=u)
    (hB : omegaHaarCompletion_pair p B B=m) (hX : omegaHaarCompletion_pair p X X=u)
    (hY : omegaHaarCompletion_pair p Y Y=v) (hXB : omegaHaarCompletion_pair p X B=𝟘)
    (hYB : omegaHaarCompletion_pair p Y B=𝟘) (hs : s*m=𝟙) (ht : t*u=𝟙)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) :
    r171FixingIsometry p B X Y T ↔
    ∀ x y : TreeR QStar, T (r169Frame p B X x y) = r169FrameTransport p B X B Y s t k (r169Frame p B X x y) := by
  constructor
  · intro hT x y
    rw [r171FixingIsometry_unique p B X Y m u v k hm hv hk hk2 hB hX hY hXB hYB T hT,
      r169FrameTransport_coordinates p B X B Y m u s t k hB hX hXB hs ht]
  · intro hT
    refine ⟨?_,?_,?_,?_⟩
    · intro x y
      exact ⟨x,k*y,(hT x y).trans (r169FrameTransport_coordinates p B X B Y m u s t k hB hX hXB hs ht x y)⟩
    · have he := (hT 𝟙 𝟘).trans (r169FrameTransport_coordinates p B X B Y m u s t k hB hX hXB hs ht 𝟙 𝟘)
      rw [mul_zero,r169Frame_first,r169Frame_first] at he
      exact he
    · intro x y a b
      rw [hT x y,hT a b]
      exact r169FrameTransport_pair p B X B Y m u v s t k hB hX hB hY hXB hYB hs ht hk2 x y a b
    · refine ⟨𝟘,k,hk,?_⟩
      have he := (hT 𝟘 𝟙).trans (r169FrameTransport_coordinates p B X B Y m u s t k hB hX hXB hs ht 𝟘 𝟙)
      rw [r169Frame_second,mul_one] at he
      exact he

theorem r171FixingIsometry_fixes_intersection (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u v k : TreeR QStar) (hm : m ≠ 𝟘) (hv : v ≠ 𝟘) (hk : 𝟘 < k) (hk2 : (k*k)*v=u)
    (hB : omegaHaarCompletion_pair p B B=m) (hX : omegaHaarCompletion_pair p X X=u)
    (hY : omegaHaarCompletion_pair p Y Y=v) (hXB : omegaHaarCompletion_pair p X B=𝟘)
    (hYB : omegaHaarCompletion_pair p Y B=𝟘)
    (hgeom : ∀ U, r171FrameMember p B X U ∧ r171FrameMember p B Y U ↔
      ∃ x : TreeR QStar, U = omegaHaarCompletion_scale p x B)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hT : r171FixingIsometry p B X Y T) (U : OmegaHaarNamedEnergyCompletion p)
    (hU : r171FrameMember p B X U ∧ r171FrameMember p B Y U) : T U = U := by
  obtain ⟨x,he⟩ := (hgeom U).mp hU
  have h := r171FixingIsometry_unique p B X Y m u v k hm hv hk hk2 hB hX hY hXB hYB T hT x 𝟘
  simp only [mul_zero] at h
  unfold r169Frame at h
  simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero] at h
  rw [he]
  exact h

theorem r171FixingIsometry_of_intersection (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hr : ∀ x y, r171FrameMember p B Y (T (r169Frame p B X x y)))
    (hfix : ∀ U, r171FrameMember p B X U ∧ r171FrameMember p B Y U → T U=U)
    (hpair : ∀ x y s t : TreeR QStar,
      omegaHaarCompletion_pair p (T (r169Frame p B X x y)) (T (r169Frame p B X s t)) =
        omegaHaarCompletion_pair p (r169Frame p B X x y) (r169Frame p B X s t))
    (hor : ∃ i j : TreeR QStar, 𝟘 < j ∧ T X = r169Frame p B Y i j) :
    r171FixingIsometry p B X Y T := by
  refine ⟨hr,hfix B ?_,hpair,hor⟩
  exact ⟨⟨𝟙,𝟘,(r169Frame_first p B X).symm⟩,⟨𝟙,𝟘,(r169Frame_first p B Y).symm⟩⟩

def r171IntersectionIsometry (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  (∀ x y, r171FrameMember p B Y (T (r169Frame p B X x y))) ∧
  (∀ U, r171FrameMember p B X U ∧ r171FrameMember p B Y U → T U=U) ∧
  (∀ x y s t : TreeR QStar,
    omegaHaarCompletion_pair p (T (r169Frame p B X x y)) (T (r169Frame p B X s t)) =
      omegaHaarCompletion_pair p (r169Frame p B X x y) (r169Frame p B X s t)) ∧
  (∃ i j : TreeR QStar, 𝟘 < j ∧ T X = r169Frame p B Y i j)

theorem r171IntersectionIsometry_iff (p : OmegaNode TreeN.zero) (B X Y : OmegaHaarNamedEnergyCompletion p)
    (m u v k : TreeR QStar) (hm : m ≠ 𝟘) (hv : v ≠ 𝟘) (hk : 𝟘 < k) (hk2 : (k*k)*v=u)
    (hB : omegaHaarCompletion_pair p B B=m) (hX : omegaHaarCompletion_pair p X X=u)
    (hY : omegaHaarCompletion_pair p Y Y=v) (hXB : omegaHaarCompletion_pair p X B=𝟘)
    (hYB : omegaHaarCompletion_pair p Y B=𝟘)
    (hgeom : ∀ U, r171FrameMember p B X U ∧ r171FrameMember p B Y U ↔
      ∃ x : TreeR QStar, U = omegaHaarCompletion_scale p x B)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) :
    r171IntersectionIsometry p B X Y T ↔ r171FixingIsometry p B X Y T := by
  constructor
  · rintro ⟨hr,hfix,hpair,hor⟩
    exact r171FixingIsometry_of_intersection p B X Y T hr hfix hpair hor
  · intro hT
    exact ⟨hT.1,r171FixingIsometry_fixes_intersection p B X Y m u v k hm hv hk hk2 hB hX hY hXB hYB hgeom T hT,
      hT.2.2.1,hT.2.2.2⟩

end Rootless
end LocalStar
