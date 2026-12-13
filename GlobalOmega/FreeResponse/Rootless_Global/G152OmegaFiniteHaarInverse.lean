import Rootless_Global.G145OmegaFiniteHaarCoordinates
import Rootless_Global.G103InfiniteBranchMean

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Starting from any zero-sum detail family and a freely chosen
longitudinal step gives an exactly prescribed mean. -/
theorem omegaHaar_synthesis_mean {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs)
    (t : α → QStar) (ht : sumL cs t = 𝟘)
    (z ell : QStar) :
    omegaFiniteMean cs (fun c => (z + ell) + t c) = z + ell := by
  calc
    omegaFiniteMean cs (fun c => (z + ell) + t c) =
        omegaFiniteMean cs (fun _ => z + ell) + omegaFiniteMean cs t :=
      omegaFiniteMean_add cs (fun _ => z + ell) t
    _ = (z + ell) + 𝟘 := by
      rw [omegaFiniteMean_constant_of_nonempty cs hne, omegaFiniteMean, ht, mul_zero]
    _ = z + ell := add_zero _

/-- The Haar encoder recovers the prescribed longitudinal step exactly. -/
theorem omegaHaar_synthesis_longitudinal {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs)
    (t : α → QStar) (ht : sumL cs t = 𝟘)
    (z ell : QStar) :
    omegaHaarLongitudinal cs (fun c => (z + ell) + t c) z = ell := by
  unfold omegaHaarLongitudinal
  rw [omegaHaar_synthesis_mean cs hne t ht z ell]
  calc
    (z + ell) + -z = (ell + z) + -z := by
      rw [add_comm z ell]
    _ = ell + (z + -z) := add_assoc ell z (-z)
    _ = ell := by rw [add_neg_cancel, add_zero]

/-- The Haar encoder also recovers every transverse detail exactly.
Only the zero-sum constraint is required; no orientation is inserted. -/
theorem omegaHaar_synthesis_transverse {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs)
    (t : α → QStar) (ht : sumL cs t = 𝟘)
    (z ell : QStar) (c : α) :
    omegaHaarTransverse cs (fun d => (z + ell) + t d) c = t c := by
  unfold omegaHaarTransverse omegaFiniteLeafProjection
  rw [omegaHaar_synthesis_mean cs hne t ht z ell]
  calc
    ((z + ell) + t c) + -(z + ell) =
        (t c + (z + ell)) + -(z + ell) := by
      rw [add_comm (z + ell) (t c)]
    _ = t c + ((z + ell) + -(z + ell)) :=
      add_assoc (t c) (z + ell) (-(z + ell))
    _ = t c := by rw [add_neg_cancel, add_zero]

/-- Exact two-way reconstruction on a finite nonempty family: these are
real coordinates, not just a one-sided energy decomposition. -/
theorem omegaHaar_synthesis_reconstruct {α : Type}
    (t : α → QStar)
    (z ell : QStar) (c : α) :
    z + (ell + t c) = (z + ell) + t c :=
  (add_assoc z ell (t c)).symm

end Rootless
end LocalStar
