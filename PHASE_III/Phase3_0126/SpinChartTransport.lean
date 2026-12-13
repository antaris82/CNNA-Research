import Phase3_0126.SpinWanderBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)
local notation "F" => p3fFrame4 o b c ρ
local notation "R" => omegaHaarCompletion_reflection o
  (r249Deep o b (b + TreeN.succ TreeN.zero) (c::ρ))
local notation "K" => R175Scalar
local notation "m" => Quat.hmulS (𝟙 : K)
local notation "J" => Quat.conjH

theorem p3ed_parity_write (q : Quat.H4 K) :
    R (p3ea_writeH o F q) = p3ea_writeH o F (J q) := by
  unfold p3ea_writeH
  rw [p3ed_response_parity o b c ρ, r175ToHamilton_from]

theorem p3ed_parity_exchanges_actions (q r : Quat.H4 K) :
    R (p3ea_leftH o F q (p3ea_writeH o F r)) = p3ea_writeH o F (m (J r) (J q)) := by
  unfold p3ea_leftH
  rw [p3ea_read_writeH, p3ed_parity_write o b c ρ, Quat.hmulS_anti]

end

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "T" => fun t => p3selTransport t o
local notation "W" => p3ebIncrement o

private theorem p3ed_transport_orthonormal (t : TreeZ) (u v : H) (h : r170OrthonormalFrame o u v) :
    r170OrthonormalFrame o (T t u) (T t v) :=
  ⟨(p3sel_transport_pair t o u u).trans h.1,
   (p3sel_transport_pair t o v v).trans h.2.1,
   (p3sel_transport_pair t o v u).trans h.2.2⟩

def p3edTransportFrame (t : TreeZ) (F : R175Frame o) : R175Frame o where
  a := T t F.a
  b := T t F.b
  c := T t F.c
  d := T t F.d
  ab := p3ed_transport_orthonormal o t F.a F.b F.ab
  cd := p3ed_transport_orthonormal o t F.c F.d F.cd
  ac := (p3sel_transport_pair t o F.a F.c).trans F.ac
  ad := (p3sel_transport_pair t o F.a F.d).trans F.ad
  bc := (p3sel_transport_pair t o F.b F.c).trans F.bc
  bd := (p3sel_transport_pair t o F.b F.d).trans F.bd

theorem p3ed_transport_embed (t : TreeZ) (F : R175Frame o) (x : R175Coordinates) :
    T t (r175Embed o F x) = r175Embed o (p3edTransportFrame o t F) x := by
  unfold r175Embed r169Frame
  simp only [p3sel_transport_add,p3sel_transport_scale,p3edTransportFrame]

theorem p3ed_transport_coordinates (t : TreeZ) (F : R175Frame o) (x : H) :
    r175Coords o (p3edTransportFrame o t F) (T t x) = r175Coords o F x := by
  unfold r175Coords
  simp only [p3edTransportFrame,p3sel_transport_pair]

theorem p3ed_moving_chart_identity (t : TreeZ) (F : R175Frame o) (q : Quat.H4 R175Scalar) :
    p3ea_readH o (p3edTransportFrame o t F) (T t (p3ea_writeH o F q)) = q := by
  unfold p3ea_readH
  rw [p3ed_transport_coordinates]
  exact p3ea_read_writeH o F q

theorem p3ed_transport_left_hamilton (t : TreeZ) (F : R175Frame o) (q : Quat.H4 R175Scalar) (x : H) :
    T t (p3ea_leftH o F q x) =
      p3ea_leftH o (p3edTransportFrame o t F) q (T t x) := by
  unfold p3ea_leftH p3ea_readH p3ea_writeH
  rw [p3ed_transport_coordinates,p3ed_transport_embed]

theorem p3ed_two_spine_cells_orthogonal (z : TreeZ) (b : TreeN) (x y : H) :
    omegaHaarCompletion_pair o
      (W ⟨.spine ((z + TreeZ.oneZ) + TreeZ.oneZ),b⟩ ⟨.spine (z + TreeZ.oneZ),b⟩ x)
      (W ⟨.spine (z + TreeZ.oneZ),b⟩ ⟨.spine z,b⟩ y) = 𝟘 :=
  p3eb_increment_orthogonal o _ _ _ _
    (p3dz_spine_step_order (z + TreeZ.oneZ) b) (omegaHaarAnchorLE_refl _)
    (p3dz_spine_step_order z b) x y

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ed_parity_write
#print axioms LocalStar.Rootless.p3ed_parity_exchanges_actions
#print axioms LocalStar.Rootless.p3ed_transport_embed
#print axioms LocalStar.Rootless.p3ed_moving_chart_identity
#print axioms LocalStar.Rootless.p3ed_transport_left_hamilton
#print axioms LocalStar.Rootless.p3ed_two_spine_cells_orthogonal
