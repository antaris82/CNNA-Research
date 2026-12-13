import Phase3_0100.GlobalCommutant
import Rootless_Global.G653HaarMarkedTwistRanks

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "S" => omegaHaarCompletion_scale p
local notation "Z" => omegaHaarCompletion_zero p
local notation "P" => omegaHaarCompletion_reminimize p

theorem p3di_invariant_range_commutes (R T : R165Endo p)
    (hR : R165SelfAdjoint p R) (hT : R165SelfAdjoint p T)
    (h : ∀ X : H, R (T (R X)) = T (R X)) (Y : H) :
    R (T Y) = T (R Y) := by
  apply omegaHaarCompletion_pair_ext p
  intro X
  calc
    B X (R (T Y)) = B (R X) (T Y) := (hR X (T Y)).symm
    _ = B (T (R X)) Y := (hT (R X) Y).symm
    _ = B (R (T (R X))) Y := by rw [h X]
    _ = B (T (R X)) (R Y) := hR _ _
    _ = B (R X) (T (R Y)) := hT _ _
    _ = B X (R (T (R Y))) := hR _ _
    _ = B X (T (R Y)) := by rw [h Y]

theorem p3di_universal_invariant_commutant (R : R165Endo p) (hR : R165SelfAdjoint p R)
    (h : ∀ a X, R (P a (R X)) = P a (R X)) : R181SectorCommutant p R := by
  intro a X
  exact p3di_invariant_range_commutes p R (P a) hR (omegaHaarCompletion_reminimize_selfAdjoint p a) (h a) X

theorem p3di_universal_record_identity (R : R165Endo p) (hR : R165SelfAdjoint p R)
    (h : ∀ a X, R (P a (R X)) = P a (R X)) (U : H) (hu : U ≠ Z) (hf : R U = U) :
    ∀ X : H, R X = X := by
  let s := p3cxAnchorScalar p R ⟨p,TreeN.zero⟩
  have hc := p3di_universal_invariant_commutant p R hR h
  have he (X : H) : R X = S s X :=
    p3cx_global_real_commutant_scalar p R hc (r176SelfAdjoint_add p R hR) (r165SelfAdjoint_scale p R hR) X
  have hn : B U U ≠ 𝟘 := fun hz => hu ((omegaHaarCompletion_pair_definite p U).mp hz)
  have hp := congrArg (B U) ((he U).symm.trans hf)
  rw [omegaHaarCompletion_pair_scale_right] at hp
  have hs : s = 𝟙 := TreeR.mul_left_cancel_of_ne hn (by
    rw [mul_comm (B U U) s,mul_one]
    exact hp)
  intro X
  rw [he X,hs,omegaHaarCompletion_scale_one]

theorem p3di_no_universal_proper_record (R : R165Endo p) (hR : R165SelfAdjoint p R)
    (U V : H) (hu : U ≠ Z) (hv : V ≠ Z) (hf : R U = U) (hk : R V = Z) :
    ¬ (∀ a X, R (P a (R X)) = P a (R X)) := by
  intro h
  exact hv ((p3di_universal_record_identity p R hR h U hu hf V).symm.trans hk)

end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3di_invariant_range_commutes
#print axioms LocalStar.Rootless.p3di_universal_invariant_commutant
#print axioms LocalStar.Rootless.p3di_universal_record_identity
#print axioms LocalStar.Rootless.p3di_no_universal_proper_record
