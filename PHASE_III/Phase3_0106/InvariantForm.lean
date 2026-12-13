import Phase3_0100.GlobalCommutant

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "S" => omegaHaarCompletion_scale p

theorem p3dd_represented_form_commutant (T : R165Endo p)
    (h : ∀ (a : OmegaHaarAnchorIndex) (X Y : H), B (P a X) (T Y) = B X (T (P a Y))) :
    R181SectorCommutant p T := by
  intro a Y
  apply omegaHaarCompletion_pair_ext p
  intro X
  calc
    B X (T (P a Y)) = B (P a X) (T Y) := (h a X Y).symm
    _ = B X (P a (T Y)) := omegaHaarCompletion_reminimize_selfAdjoint p a X (T Y)

theorem p3dd_represented_form_scalar (T : R165Endo p)
    (ha : ∀ X Y, T (omegaHaarCompletion_add p X Y) = omegaHaarCompletion_add p (T X) (T Y))
    (hs : ∀ r X, T (S r X) = S r (T X))
    (h : ∀ a X Y, B (P a X) (T Y) = B X (T (P a Y)))
    (X Y : H) : B X (T Y) = p3cxAnchorScalar p T ⟨p,TreeN.zero⟩ * B X Y := by
  rw [p3cx_global_real_commutant_scalar p T (p3dd_represented_form_commutant p T h) ha hs Y,
    omegaHaarCompletion_pair_scale_right]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dd_represented_form_commutant
#print axioms LocalStar.Rootless.p3dd_represented_form_scalar
