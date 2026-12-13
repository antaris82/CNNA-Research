import Rootless_Global.G60FiniteTheveninTreeGrammar

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A pinned junction is seen across its incoming primitive unit edge.
    Every downstream branch is evaluated at the prescribed junction value.
    There is no infinite conductance in the resulting finite profile. -/
def omegaPinnedJunctionProfile (a : QStar)
    (L : List OmegaTheveninProfile) : OmegaTheveninProfile :=
  { conductance := 𝟙
    source := a
    residual := omegaParallelEnergy L a }

/-- A pinned internal junction keeps its full downstream energy as a residual. -/
theorem omegaPinnedJunction_energy (a x : QStar)
    (L : List OmegaTheveninProfile) :
    omegaTheveninEnergy (omegaPinnedJunctionProfile a L) x =
      (x + -a) * (x + -a) + omegaParallelEnergy L a := by
  change omegaParallelEnergy L a + 𝟙 * ((x + -a) * (x + -a)) =
    (x + -a) * (x + -a) + omegaParallelEnergy L a
  rw [one_mul]
  exact add_comm _ _

/-- The incoming primitive edge has unit conductance, even at a pinned vertex. -/
theorem omegaPinnedJunction_conductance_pos (a : QStar)
    (L : List OmegaTheveninProfile) :
    𝟘 < (omegaPinnedJunctionProfile a L).conductance := by
  change (𝟘 : QStar) < 𝟙
  exact TOField.zero_lt_one (K := QStar)

/-- The pinned source is the given terminal datum, not a free mean. -/
theorem omegaPinnedJunction_source (a : QStar)
    (L : List OmegaTheveninProfile) :
    (omegaPinnedJunctionProfile a L).source = a := rfl

/-- Two finite groups of descendants can be evaluated independently. -/
theorem omegaPinnedJunction_residual_append (a : QStar)
    (L M : List OmegaTheveninProfile) :
    (omegaPinnedJunctionProfile a (appL L M)).residual =
      (omegaPinnedJunctionProfile a L).residual +
        (omegaPinnedJunctionProfile a M).residual := by
  change sumL (appL L M) (fun P => omegaTheveninEnergy P a) =
    sumL L (fun P => omegaTheveninEnergy P a) +
      sumL M (fun P => omegaTheveninEnergy P a)
  exact sumL_appL L M _

/-- A pinned vertex without descendants reduces to a unit terminal edge. -/
theorem omegaPinnedJunction_empty (a x : QStar) :
    omegaTheveninEnergy (omegaPinnedJunctionProfile a []) x =
      (x + -a) * (x + -a) := by
  rw [omegaPinnedJunction_energy]
  change (x + -a) * (x + -a) + 𝟘 = (x + -a) * (x + -a)
  exact add_zero _

end Rootless
end LocalStar
