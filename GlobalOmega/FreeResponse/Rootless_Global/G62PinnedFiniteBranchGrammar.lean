import Rootless_Global.G61PinnedJunctionProfiles

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Finite abstract branch syntax that permits prescribed voltages at
    internal junctions.  An edge always connects the outside attachment
    to a branch; `merge` has no extra edge.  Identification with a specific
    primitive Ω-hull is a separate, not-yet-proved geometric theorem. -/
inductive OmegaPinnedFiniteBranch where
  | terminal (value : QStar) : OmegaPinnedFiniteBranch
  | extend (subtree : OmegaPinnedFiniteBranch) : OmegaPinnedFiniteBranch
  | merge (left right : OmegaPinnedFiniteBranch) : OmegaPinnedFiniteBranch
  | pinned (value : QStar) (descendants : OmegaPinnedFiniteBranch) : OmegaPinnedFiniteBranch

/-- Exact finite rational profile *candidate*, including pinned interior nodes.
    In particular a pinned node contributes a residual equal to the energy
    of all of its descendants evaluated at that fixed voltage. -/
def omegaPinnedBranchProfile : OmegaPinnedFiniteBranch → OmegaTheveninProfile
  | .terminal a =>
      { conductance := 𝟙, source := a, residual := 𝟘 }
  | .extend t =>
      let P := omegaPinnedBranchProfile t
      { conductance := omegaSeriesEffectiveConductance P.conductance
        source := P.source, residual := P.residual }
  | .merge l r =>
      omegaParallelTwo (omegaPinnedBranchProfile l) (omegaPinnedBranchProfile r)
  | .pinned a t =>
      omegaPinnedJunctionProfile a [omegaPinnedBranchProfile t]

/-- Every effective conductance of the extended grammar is strictly positive. -/
theorem omegaPinnedBranchProfile_pos (t : OmegaPinnedFiniteBranch) :
    𝟘 < (omegaPinnedBranchProfile t).conductance := by
  induction t with
  | terminal a =>
      exact TOField.zero_lt_one (K := QStar)
  | extend t ih =>
      change 𝟘 < omegaSeriesEffectiveConductance
        (omegaPinnedBranchProfile t).conductance
      exact omegaSeriesEffectiveConductance_pos _ ih
  | merge l r hl hr =>
      change 𝟘 < (omegaParallelTwo
        (omegaPinnedBranchProfile l) (omegaPinnedBranchProfile r)).conductance
      exact omegaParallelTwo_conductance_pos _ _ hl (le_of_lt hr)
  | pinned a t _ih =>
      exact omegaPinnedJunction_conductance_pos a [omegaPinnedBranchProfile t]

/-- Terminal leaves retain the primitive unit-edge energy. -/
theorem omegaPinnedBranch_terminal_energy (a x : QStar) :
    omegaTheveninEnergy (omegaPinnedBranchProfile (.terminal a)) x =
      (x + -a) * (x + -a) := by
  change 𝟘 + 𝟙 * ((x + -a) * (x + -a)) = (x + -a) * (x + -a)
  rw [one_mul, zero_add]

/-- Pinning a junction does not eliminate its downstream residual. -/
theorem omegaPinnedBranch_pinned_energy (t : OmegaPinnedFiniteBranch)
    (a x : QStar) :
    omegaTheveninEnergy (omegaPinnedBranchProfile (.pinned a t)) x =
      (x + -a) * (x + -a) +
        omegaTheveninEnergy (omegaPinnedBranchProfile t) a := by
  change omegaTheveninEnergy
    (omegaPinnedJunctionProfile a [omegaPinnedBranchProfile t]) x =
      (x + -a) * (x + -a) +
        omegaTheveninEnergy (omegaPinnedBranchProfile t) a
  rw [omegaPinnedJunction_energy]
  change (x + -a) * (x + -a) +
    (omegaTheveninEnergy (omegaPinnedBranchProfile t) a + 𝟘) =
      (x + -a) * (x + -a) +
        omegaTheveninEnergy (omegaPinnedBranchProfile t) a
  rw [add_zero]

/-- Independent merging of two abstract branches is exactly represented. -/
theorem omegaPinnedBranch_merge_energy (l r : OmegaPinnedFiniteBranch)
    (x : QStar) :
    omegaTheveninEnergy (omegaPinnedBranchProfile l) x +
      omegaTheveninEnergy (omegaPinnedBranchProfile r) x =
        omegaTheveninEnergy (omegaPinnedBranchProfile (.merge l r)) x := by
  change omegaTheveninEnergy (omegaPinnedBranchProfile l) x +
    omegaTheveninEnergy (omegaPinnedBranchProfile r) x =
      omegaTheveninEnergy (omegaParallelTwo
        (omegaPinnedBranchProfile l) (omegaPinnedBranchProfile r)) x
  exact omegaParallelTwo_energy _ _
    (omegaPinnedBranchProfile_pos l)
    (le_of_lt (omegaPinnedBranchProfile_pos r)) x

/-- The primitive series step still has a uniquely minimising interior node;
    its closed-form reduced energy requires a further algebraic proof. -/
theorem omegaPinnedBranch_series_min (t : OmegaPinnedFiniteBranch)
    (x z : QStar) :
    omegaSeriesEnergy (omegaPinnedBranchProfile t) x
        (omegaSeriesOptimalNode (omegaPinnedBranchProfile t) x) ≤
      omegaSeriesEnergy (omegaPinnedBranchProfile t) x z :=
  omegaSeriesOptimalNode_min (omegaPinnedBranchProfile t) x z
    (le_of_lt (omegaPinnedBranchProfile_pos t))

end Rootless
end LocalStar
