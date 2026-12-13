import Rootless_Global.G21FiniteMeanProjection
import Rootless_Global.G27BalancedCenterUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A finite longitudinal voltage step from the actual center to the mean
of a chosen nonempty family of neighbors. No global ground is selected. -/
def omegaHaarLongitudinal {α : Type} (cs : List α)
    (a : α → QStar) (z : QStar) : QStar :=
  omegaFiniteMean cs a + -z

/-- Transverse detail of a chosen finite family; this is the existing
finite mean projection, not a new number carrier. -/
def omegaHaarTransverse {α : Type} (cs : List α)
    (a : α → QStar) (c : α) : QStar :=
  omegaFiniteLeafProjection cs a c

/-- Reconstruction from one center value, its longitudinal step and the
transverse detail of each selected neighbor. -/
theorem omegaHaar_reconstruct {α : Type} (cs : List α)
    (a : α → QStar) (z : QStar) (c : α) :
    z + (omegaHaarLongitudinal cs a z + omegaHaarTransverse cs a c) =
      a c := by
  unfold omegaHaarLongitudinal omegaHaarTransverse
    omegaFiniteLeafProjection
  calc
    z + ((omegaFiniteMean cs a + -z) +
        (a c + -omegaFiniteMean cs a)) =
      z + ((a c + -omegaFiniteMean cs a) +
        (omegaFiniteMean cs a + -z)) := by
          rw [add_comm (omegaFiniteMean cs a + -z)
            (a c + -omegaFiniteMean cs a)]
    _ = z + (a c + -z) := by
      rw [CRing.sub_add_sub]
    _ = a c := by
      rw [add_comm z (a c + -z)]
      exact LocalStar.sub_add_cancel' (a c) z

/-- The detail coordinates have total zero, for any nonempty chosen list.
This statement is independent of a grounding choice. -/
theorem omegaHaar_transverse_balance {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs) (a : α → QStar) :
    sumL cs (omegaHaarTransverse cs a) = 𝟘 :=
  omegaFiniteLeafProjection_balance cs hne a

/-- Intrinsic squared transverse detail energy. -/
def omegaHaarVariance {α : Type}
    (cs : List α) (a : α → QStar) : QStar :=
  sumL cs (fun c =>
    (omegaFiniteMean cs a + -a c) * (omegaFiniteMean cs a + -a c))

/-- Retained longitudinal energy, including its precise multiplicity. -/
def omegaHaarLongEnergy {α : Type}
    (cs : List α) (a : α → QStar) (z : QStar) : QStar :=
  sumL cs (fun _ =>
    (z + -omegaFiniteMean cs a) * (z + -omegaFiniteMean cs a))

/-- A finite retained star decomposes exactly into transverse and
longitudinal energies. The latter must not be equated with the gauge kernel
of the Schur-reduced operator. -/
theorem omegaHaar_energy_decomposition {α : Type}
    (cs : List α) (hne : ∃ c, InL c cs)
    (a : α → QStar) (z : QStar) :
    sumL cs (fun c => (z + -a c) * (z + -a c)) =
      omegaHaarVariance cs a + omegaHaarLongEnergy cs a z := by
  have h := omegaFiniteVarianceDecomposition cs a (omegaFiniteMean cs a) z
  rw [omegaFiniteMean_balance cs hne a, mul_zero, mul_zero, add_zero] at h
  exact h

/-- Finite free elimination retains precisely the transverse energy. -/
theorem omegaHaar_free_center_energy {α : Type}
    (cs : List α) (a : α → QStar) :
    sumL cs (fun c =>
      (omegaFiniteMean cs a + -a c) *
        (omegaFiniteMean cs a + -a c)) = omegaHaarVariance cs a := rfl

/-- The center's finite longitudinal step is zero at its free mean. -/
theorem omegaHaar_free_center_longitudinal {α : Type}
    (cs : List α) (a : α → QStar) :
    omegaHaarLongitudinal cs a (omegaFiniteMean cs a) = 𝟘 := by
  unfold omegaHaarLongitudinal
  exact add_neg_cancel _

/-- The primitive edge drop is the sum of the transverse detail and
the retained longitudinal step. -/
theorem omegaHaar_longitudinal_from_reconstruction {α : Type}
    (cs : List α) (a : α → QStar) (z : QStar) (c : α) :
    a c + -z = omegaHaarTransverse cs a c + omegaHaarLongitudinal cs a z := by
  unfold omegaHaarTransverse omegaHaarLongitudinal
    omegaFiniteLeafProjection
  exact (CRing.sub_add_sub (a c) (omegaFiniteMean cs a) z).symm

end Rootless
end LocalStar
