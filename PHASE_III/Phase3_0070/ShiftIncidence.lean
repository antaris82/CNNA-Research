import Phase3_0070.SingleShiftAdjoint

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "F" => p3bsSingleShift o b x ρ
local notation "G" => p3bsSingleBack o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "ad" => p3hPairAdd o b x ρ
local notation "sc" => p3hPairScale o b x ρ
local notation "Z" => p3hPairZero o b x ρ

def p3btScaleIncidence (a : TreeR QStar) (A : V) : V := ad A (sc (-a) (F A))

def p3btScaleDivergence (a : TreeR QStar) (A : V) : V := ad A (sc (-a) (G A))

local notation "B" => p3btScaleIncidence o b x ρ
local notation "C" => p3btScaleDivergence o b x ρ

theorem p3bt_scale_incidence_adjoint (a : TreeR QStar) (A Y : V) : E (B a A) Y = E A (C a Y) := by
  unfold p3btScaleIncidence p3btScaleDivergence
  rw [p3z_pair_add_left,p3m_pair_scale_left,p3h_pair_E_add_right,p3h_pair_E_scale_right,p3bt_single_shift_adjoint]

theorem p3bt_scale_divergence_orthogonal (a : TreeR QStar) (Y : V) :
    C a Y = Z ↔ ∀ A : V, E (B a A) Y = 𝟘 := by
  constructor
  · intro h A
    rw [p3bt_scale_incidence_adjoint,h]
    unfold p3hPairE
    rw [p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_right]
  · intro h
    have he := h (C a Y)
    rw [p3bt_scale_incidence_adjoint] at he
    exact (p3h_pair_E_definite o b x ρ _).1 he

theorem p3bt_scale_incidence_gram (a : TreeR QStar) (A Y : V) :
    E (B a A) (B a Y) = (E A Y + (-a)*E A (F Y)) + (-a)*(E (F A) Y + (-a)*E A Y) := by
  unfold p3btScaleIncidence
  rw [p3z_pair_add_left,p3m_pair_scale_left,p3h_pair_E_add_right,p3h_pair_E_add_right,
    p3h_pair_E_scale_right,p3h_pair_E_scale_right,p3bs_single_shift_pair]

theorem p3bt_scale_divergence_normal (a : TreeR QStar) (A Y : V) :
    E (C a (B a A)) Y = E (B a A) (B a Y) := by
  rw [p3m_pair_symm o b x ρ (C a (B a A)) Y,← p3bt_scale_incidence_adjoint,p3m_pair_symm o b x ρ (B a Y) (B a A)]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3btScaleIncidence
#print axioms LocalStar.Rootless.p3btScaleDivergence
#print axioms LocalStar.Rootless.p3bt_scale_incidence_adjoint
#print axioms LocalStar.Rootless.p3bt_scale_divergence_orthogonal
#print axioms LocalStar.Rootless.p3bt_scale_incidence_gram
#print axioms LocalStar.Rootless.p3bt_scale_divergence_normal
