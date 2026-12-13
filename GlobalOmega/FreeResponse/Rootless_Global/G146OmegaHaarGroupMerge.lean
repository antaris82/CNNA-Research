import Rootless_Global.G145OmegaFiniteHaarCoordinates

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The within-group residual energies of two finite marked groups. -/
def omegaHaarWithinTwo {α : Type}
    (cs ds : List α) (a : α → QStar) : QStar :=
  omegaHaarVariance cs a + omegaHaarVariance ds a

/-- The energy of two group mean values relative to one common center.
The same center variable is deliberately shared by both groups. -/
def omegaHaarGroupCenterEnergy {α : Type}
    (cs ds : List α) (a : α → QStar) (z : QStar) : QStar :=
  omegaHaarLongEnergy cs a z + omegaHaarLongEnergy ds a z

/-- Lossless two-group decomposition, without silently minimizing two
separate centers. No disjointness assumption is needed for the algebra;
for an actual primitive edge partition the lists must be disjoint. -/
theorem omegaHaar_two_group_energy {α : Type}
    (cs ds : List α)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (a : α → QStar) (z : QStar) :
    sumL (appL cs ds) (fun c => (z + -a c) * (z + -a c)) =
      omegaHaarWithinTwo cs ds a + omegaHaarGroupCenterEnergy cs ds a z := by
  calc
    sumL (appL cs ds) (fun c => (z + -a c) * (z + -a c)) =
      sumL cs (fun c => (z + -a c) * (z + -a c)) +
      sumL ds (fun c => (z + -a c) * (z + -a c)) :=
        sumL_appL cs ds _
    _ = (omegaHaarVariance cs a + omegaHaarLongEnergy cs a z) +
          (omegaHaarVariance ds a + omegaHaarLongEnergy ds a z) := by
        rw [omegaHaar_energy_decomposition cs hcs a z,
          omegaHaar_energy_decomposition ds hds a z]
    _ = omegaHaarWithinTwo cs ds a +
          omegaHaarGroupCenterEnergy cs ds a z := by
        unfold omegaHaarWithinTwo omegaHaarGroupCenterEnergy
        exact add_add_add_comm _ _ _ _

/-- Between-group energy in the pooled freely minimized star.
It is expressed by actual rational finite sums, without presupposing a
closed-form rational factor p*q/(p+q). -/
def omegaHaarBetweenTwo {α : Type}
    (cs ds : List α) (a : α → QStar) : QStar :=
  omegaHaarGroupCenterEnergy cs ds a (omegaFiniteMean (appL cs ds) a)

/-- The transverse energy of the freely minimized union contains the
within-group transverse energies PLUS the between-group mode. -/
theorem omegaHaar_merged_variance {α : Type}
    (cs ds : List α)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (a : α → QStar) :
    omegaHaarVariance (appL cs ds) a =
      omegaHaarWithinTwo cs ds a + omegaHaarBetweenTwo cs ds a := by
  let m := omegaFiniteMean (appL cs ds) a
  have hUnion : ∃ c, InL c (appL cs ds) := by
    obtain ⟨c, hc⟩ := hcs
    exact ⟨c, inL_appL_left ds hc⟩
  have hAll := omegaHaar_energy_decomposition (appL cs ds) hUnion a m
  have hLong : omegaHaarLongEnergy (appL cs ds) a m = 𝟘 := by
    unfold omegaHaarLongEnergy
    change sumL (appL cs ds) (fun _ => (m + -m) * (m + -m)) = 𝟘
    rw [add_neg_cancel, zero_mul, sumL_zero]
  rw [hLong, add_zero] at hAll
  have hTwo := omegaHaar_two_group_energy cs ds hcs hds a m
  change sumL (appL cs ds) (fun c => (m + -a c) * (m + -a c)) =
      omegaHaarWithinTwo cs ds a + omegaHaarBetweenTwo cs ds a at hTwo
  exact hAll.symm.trans hTwo

/-- The between-group contribution is nonnegative. -/
theorem omegaHaar_between_nonneg {α : Type}
    (cs ds : List α) (a : α → QStar) :
    𝟘 ≤ omegaHaarBetweenTwo cs ds a := by
  unfold omegaHaarBetweenTwo omegaHaarGroupCenterEnergy omegaHaarLongEnergy
  have hA : 𝟘 ≤ sumL cs (fun _ =>
      (omegaFiniteMean (appL cs ds) a + -omegaFiniteMean cs a) *
      (omegaFiniteMean (appL cs ds) a + -omegaFiniteMean cs a)) :=
    sumL_nonneg (fun _ _ => mul_self_nonneg _)
  have hB : 𝟘 ≤ sumL ds (fun _ =>
      (omegaFiniteMean (appL cs ds) a + -omegaFiniteMean ds a) *
      (omegaFiniteMean (appL cs ds) a + -omegaFiniteMean ds a)) :=
    sumL_nonneg (fun _ _ => mul_self_nonneg _)
  have h := add_le_add hA hB
  rw [add_zero] at h
  exact h

/-- The grouped sum itself is associative. This is a statement about
finite energy accounting, not about noncommutative history operators. -/
theorem omegaHaar_grouped_energy_assoc {α : Type}
    (cs ds es : List α) (a : α → QStar) (z : QStar) :
    sumL (appL (appL cs ds) es)
      (fun c => (z + -a c) * (z + -a c)) =
    sumL (appL cs (appL ds es))
      (fun c => (z + -a c) * (z + -a c)) := by
  rw [appL_assoc]

end Rootless
end LocalStar
