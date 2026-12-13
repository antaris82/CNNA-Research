import Rootless_Global.G56WeightedFiniteVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A finite quadratic branch response. `residual` records energy already
    dissipated inside the branch and must not be discarded under reduction. -/
structure OmegaTheveninProfile where
  conductance : QStar
  source : QStar
  residual : QStar

/-- Minimal internal energy of a branch at a prescribed attachment voltage. -/
def omegaTheveninEnergy (P : OmegaTheveninProfile) (x : QStar) : QStar :=
  P.residual + P.conductance * ((x + -P.source) * (x + -P.source))

/-- Independent branches at the same vertex add their energies. -/
def omegaParallelEnergy (L : List OmegaTheveninProfile) (x : QStar) : QStar :=
  sumL L (fun P => omegaTheveninEnergy P x)

/-- The optimum voltage at an unpinned junction with nonzero total conductance. -/
def omegaParallelCentre (L : List OmegaTheveninProfile) : QStar :=
  omegaWeightedCenter L (fun P => P.conductance) (fun P => P.source)

/-- A parallel junction retains both the sum of pre-existing residual energies
    and the extra cost of conflicting source voltages. -/
def omegaParallelProfile (L : List OmegaTheveninProfile) : OmegaTheveninProfile :=
  { conductance := omegaWeightedTotal L (fun P => P.conductance)
    source := omegaParallelCentre L
    residual := sumL L (fun P => P.residual) +
      omegaWeightedSquareEnergy L (fun P => P.conductance)
        (fun P => P.source) (omegaParallelCentre L) }

/-- The whole family reduces exactly to one quadratic profile. -/
theorem omegaParallelProfile_energy (L : List OmegaTheveninProfile)
    (hC : omegaWeightedTotal L (fun P => P.conductance) ≠ 𝟘)
    (x : QStar) :
    omegaParallelEnergy L x = omegaTheveninEnergy (omegaParallelProfile L) x := by
  have hv := omegaWeightedVariance_atCenter L
    (fun P : OmegaTheveninProfile => P.conductance)
    (fun P : OmegaTheveninProfile => P.source) hC x
  calc
    omegaParallelEnergy L x = sumL L (fun P => P.residual) +
        omegaWeightedSquareEnergy L (fun P => P.conductance)
          (fun P => P.source) x := by
        unfold omegaParallelEnergy omegaTheveninEnergy omegaWeightedSquareEnergy
        rw [sumL_add]
    _ = sumL L (fun P => P.residual) +
          (omegaWeightedSquareEnergy L (fun P => P.conductance)
              (fun P => P.source) (omegaParallelCentre L) +
            omegaWeightedTotal L (fun P => P.conductance) *
              ((x + -omegaParallelCentre L) * (x + -omegaParallelCentre L))) := by
        exact congrArg (fun t : QStar => sumL L (fun P => P.residual) + t) hv
    _ = omegaTheveninEnergy (omegaParallelProfile L) x := by
        unfold omegaTheveninEnergy omegaParallelProfile
        exact (add_assoc _ _ _).symm

/-- The best unpinned junction voltage is the weighted mean of branch sources. -/
theorem omegaParallelCentre_min (L : List OmegaTheveninProfile)
    (hw : ∀ P, InL P L → 𝟘 ≤ P.conductance)
    (hC : omegaWeightedTotal L (fun P => P.conductance) ≠ 𝟘)
    (x : QStar) :
    omegaParallelEnergy L (omegaParallelCentre L) ≤ omegaParallelEnergy L x := by
  have h := omegaWeightedSquareEnergy_min L
    (fun P : OmegaTheveninProfile => P.conductance)
    (fun P : OmegaTheveninProfile => P.source) hw hC x
  have hh := add_le_add_left (sumL L (fun P => P.residual)) h
  unfold omegaParallelEnergy omegaTheveninEnergy
  rw [sumL_add, sumL_add]
  exact hh

/-- Strictly positive aggregate conductance gives a unique junction voltage. -/
theorem omegaParallelCentre_unique (L : List OmegaTheveninProfile)
    (hC : 𝟘 < omegaWeightedTotal L (fun P => P.conductance))
    (x : QStar)
    (hopt : omegaParallelEnergy L x ≤
      omegaParallelEnergy L (omegaParallelCentre L)) :
    x = omegaParallelCentre L := by
  have hh : omegaWeightedSquareEnergy L
      (fun P : OmegaTheveninProfile => P.conductance)
      (fun P : OmegaTheveninProfile => P.source) x ≤
    omegaWeightedSquareEnergy L
      (fun P : OmegaTheveninProfile => P.conductance)
      (fun P : OmegaTheveninProfile => P.source)
        (omegaParallelCentre L) := by
    have he := hopt
    unfold omegaParallelEnergy omegaTheveninEnergy at he
    rw [sumL_add, sumL_add] at he
    let k := sumL L (fun P => P.residual)
    change k + omegaWeightedSquareEnergy L (fun P => P.conductance)
      (fun P => P.source) x ≤
      k + omegaWeightedSquareEnergy L (fun P => P.conductance)
      (fun P => P.source) (omegaParallelCentre L) at he
    have hcancel (a : QStar) : (k + a) + -k = a := by
      rw [add_assoc, add_comm a (-k), ← add_assoc,
        add_neg_cancel, zero_add]
    have hd := add_le_add_right (-k) he
    rw [hcancel, hcancel] at hd
    exact hd
  exact omegaWeightedSquareEnergy_unique L
    (fun P : OmegaTheveninProfile => P.conductance)
    (fun P : OmegaTheveninProfile => P.source) hC x hh

end Rootless
end LocalStar
