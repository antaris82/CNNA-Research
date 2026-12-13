import Phase3_0180.GenesisResponseComplementAtlas
import Phase3_0180.GenesisRegionPreservingPhase
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "c" => p3daBinaryChild
local notation "W" => ffReturningPhaseStep
local notation "a" => (ffPhaseOutput ffRegionalSeparationSite)

theorem ff_atlas_ternary_full_polynomial (p : N) (x : H p) :
    r228AnglePoly p (r249Base p o) (r249Deep p o TreeN.one [c,c])
      (r249CL o TreeN.one [c,c]) x = Z p :=
  r249C_path_poly p o TreeN.one (TreeN.zero_le _) c [c] x

theorem ff_atlas_ternary_middle_rank_one (p : N) (x : H p) :
    r247Emid p (r249Base p o) (r249Deep p o TreeN.one [c,c])
      (r249CL o TreeN.one [c,c]) (r249CN o TreeN.one [c,c]) x =
    omegaHaarCompletion_scale p
      (r249CK o [c,c] * B p x (r249Eta p o [c,c])) (r249Eta p o [c,c]) :=
  r249C_path_rank_one p o TreeN.one (TreeN.zero_lt_succ o) c [c] x

theorem ff_atlas_returning_equal_visible (p : N) (x y : H p)
    (he : P p a x = P p a y) : P p a (W p x) = P p a (W p y) := by
  calc
    _ = W p (P p a x) := ff_returning_phase_commutes p x
    _ = W p (P p a y) := congrArg (W p) he
    _ = _ := (ff_returning_phase_commutes p y).symm

theorem ff_atlas_returning_equal_visible_iff (p : N) (x y : H p) :
    P p a (W p x) = P p a (W p y) ↔ P p a x = P p a y := by
  constructor
  · intro he
    have hh := ff_atlas_returning_equal_visible p (W p x) (W p y) he
    rw [ff_returning_phase_involutive p x,ff_returning_phase_involutive p y] at hh
    exact hh
  · exact ff_atlas_returning_equal_visible p x y

theorem ff_atlas_two_step_visible_energy (p : N) (b d : OmegaHaarAnchorIndex) (x : H p) :
    omegaHaarCompletion_energy p x =
      (omegaHaarCompletion_energy p (P p d (P p b x)) +
        omegaHaarCompletion_energy p (omegaHaarCompletion_residual p d (P p b x))) +
        omegaHaarCompletion_energy p (omegaHaarCompletion_residual p b x) := by
  calc
    _ = omegaHaarCompletion_energy p (P p b x) +
        omegaHaarCompletion_energy p (omegaHaarCompletion_residual p b x) :=
      omegaHaarCompletion_reminimize_pythagoras p b x
    _ = _ := congrArg (fun r : TreeR QStar => r +
        omegaHaarCompletion_energy p (omegaHaarCompletion_residual p b x))
      (omegaHaarCompletion_reminimize_pythagoras p d (P p b x))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_atlas_ternary_full_polynomial
#print axioms LocalStar.Rootless.ff_atlas_ternary_middle_rank_one
#print axioms LocalStar.Rootless.ff_atlas_returning_equal_visible
#print axioms LocalStar.Rootless.ff_atlas_returning_equal_visible_iff
#print axioms LocalStar.Rootless.ff_atlas_two_step_visible_energy
