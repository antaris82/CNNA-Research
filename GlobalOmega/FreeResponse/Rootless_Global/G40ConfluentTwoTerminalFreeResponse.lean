import Rootless_Global.G39ConfluentWeightedCutPotential
import Rootless_Global.G36ConfluentUnconditionalEnergy
import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A certified primitive confluent path between distinct vertices has
    a strictly positive length in the *project* rational number structure. -/
theorem omegaConfluentDistance_cast_pos
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) :
    (𝟘 : QStar) < natCast (omegaConfluentDistance p) := by
  have hL := omegaConfluentPathDrops_nonempty u v p (fun _ => (𝟘 : QStar)) hne
  have hp := omegaFiniteCountPositive
    (omegaConfluentPathDrops u v p (fun _ => (𝟘 : QStar))) hL
  rw [omegaConfluentPathDrops_count] at hp
  exact hp

/-- Slope of the globally energy-minimizing two-terminal field; its
    denominator is the *derived primitive path length*. -/
def omegaConfluentSeriesSlope
    {u v : OmegaNode TreeN.zero} (p : OmegaConfluentPath u v)
    (a b : QStar) : QStar :=
  inv (natCast (omegaConfluentDistance p)) * (a + -b)

def omegaConfluentSeriesPotential
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a b : QStar) : OmegaNode TreeN.zero → QStar :=
  omegaConfluentWeightedPotential u v p a (omegaConfluentSeriesSlope p a b)

def omegaConfluentSeriesEnergy
    {u v : OmegaNode TreeN.zero} (p : OmegaConfluentPath u v)
    (a b : QStar) : QStar :=
  inv (natCast (omegaConfluentDistance p)) *
    ((a + -b) * (a + -b))

/-- The derived length multiplied by the slope is the terminal difference. -/
theorem omegaConfluentSeriesSlope_mul_length
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (a b : QStar) :
    natCast (omegaConfluentDistance p) *
      omegaConfluentSeriesSlope p a b = a + -b := by
  have hpos := omegaConfluentDistance_cast_pos u v p hne
  have hn : (natCast (omegaConfluentDistance p) : QStar) ≠ 𝟘 :=
    (ne_of_lt hpos).symm
  unfold omegaConfluentSeriesSlope
  rw [← mul_assoc, LocalStar.mul_inv_self hn, one_mul]

/-- Exact algebraic conversion of the supported finite energy into
    the series-law expression Δ²/d. -/
theorem omegaConfluentSeriesEnergy_eq_length_times_slope
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (a b : QStar) :
    natCast (omegaConfluentDistance p) *
      (omegaConfluentSeriesSlope p a b * omegaConfluentSeriesSlope p a b) =
        omegaConfluentSeriesEnergy p a b := by
  let n : QStar := natCast (omegaConfluentDistance p)
  let t : QStar := omegaConfluentSeriesSlope p a b
  have hnt : n * t = a + -b :=
    omegaConfluentSeriesSlope_mul_length u v p hne a b
  change n * (t * t) = inv n * ((a + -b) * (a + -b))
  calc
    n * (t * t) = (n * t) * t := (mul_assoc n t t).symm
    _ = (a + -b) * t := by rw [hnt]
    _ = (a + -b) * (inv n * (a + -b)) := rfl
    _ = inv n * ((a + -b) * (a + -b)) := by
      calc
        (a + -b) * (inv n * (a + -b)) =
            ((a + -b) * inv n) * (a + -b) :=
          (mul_assoc _ _ _).symm
        _ = (inv n * (a + -b)) * (a + -b) := by
          rw [mul_comm (a + -b) (inv n)]
        _ = inv n * ((a + -b) * (a + -b)) := mul_assoc _ _ _

/-- The independent cut construction realizes both arbitrary rational
    terminal data on the entire primitive Ω-tree. -/
theorem omegaConfluentSeriesPotential_terminal
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (a b : QStar) :
    omegaConfluentSeriesPotential u v p a b u = a ∧
      omegaConfluentSeriesPotential u v p a b v = b := by
  let U := omegaConfluentSeriesPotential u v p a b
  have ha : U u = a := omegaConfluentWeightedPotential_anchor u v p a
    (omegaConfluentSeriesSlope p a b)
  have hdrop := omegaConfluentWeightedPotential_endpointDifference u v p a
    (omegaConfluentSeriesSlope p a b)
  have hnt := omegaConfluentSeriesSlope_mul_length u v p hne a b
  change U u + -U v = _ at hdrop
  rw [ha, hnt] at hdrop
  have hneg : -U v = -b := CRing.add_left_cancel hdrop
  have hb := congrArg (fun x : QStar => -x) hneg
  rw [neg_neg, neg_neg] at hb
  exact ⟨ha, hb⟩

/-- The candidate has the claimed global energy bound, not just a bound
    on the finite path. This invokes finite primitive cut superposition. -/
theorem omegaConfluentSeriesPotential_globalBound
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (a b : QStar) :
    omegaEnergyBound TreeN.zero (omegaConfluentSeriesPotential u v p a b)
      (omegaConfluentSeriesEnergy p a b) := by
  have hh := omegaConfluentWeightedPotential_globalBound u v p a
    (omegaConfluentSeriesSlope p a b)
  rw [omegaConfluentSeriesEnergy_eq_length_times_slope u v p hne a b] at hh
  exact hh

/-- Exact primitive energy saturates the global bound on the *simple path*. -/
theorem omegaConfluentSeriesPotential_saturates
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (a b : QStar) :
    omegaEnergyOn TreeN.zero (omegaConfluentSeriesPotential u v p a b)
      (appL (omegaUpEdges u p.leftLength)
        (omegaUpEdges v p.rightLength)) =
          omegaConfluentSeriesEnergy p a b := by
  have hh := omegaConfluentWeightedPotential_energyOn u v p a
    (omegaConfluentSeriesSlope p a b)
  rw [omegaConfluentSeriesEnergy_eq_length_times_slope u v p hne a b] at hh
  exact hh

/-- The independent global two-terminal free-response theorem for EVERY
    distinct pair of primitive Ω-vertices, without importing finite
    LocalStar responses, charts or analytic completions. -/
theorem omegaFiniteFreeResponse_confluentPair
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse [u, v] g
      (omegaConfluentSeriesPotential u v p (g u) (g v))
      (omegaConfluentSeriesEnergy p (g u) (g v)) := by
  let U := omegaConfluentSeriesPotential u v p (g u) (g v)
  let E := omegaConfluentSeriesEnergy p (g u) (g v)
  have htrace := omegaConfluentSeriesPotential_terminal u v p hne (g u) (g v)
  constructor
  · intro w hw
    change w = u ∨ w = v ∨ False at hw
    cases hw with
    | inl he =>
        rw [he]
        exact htrace.1
    | inr he =>
        cases he with
        | inl he =>
            rw [he]
            exact htrace.2
        | inr he => exact he.elim
  · constructor
    · exact omegaConfluentSeriesPotential_globalBound u v p hne (g u) (g v)
    · intro V M htraceV hM
      have hbound := omegaConfluentPath_square_le_distance_mul_energy
        u v p V M hne hM
      have hu : V u = g u := htraceV u (Or.inl rfl)
      have hv : V v = g v := htraceV v (Or.inr (Or.inl rfl))
      rw [hu, hv] at hbound
      let n : QStar := natCast (omegaConfluentDistance p)
      have hnpos : 𝟘 < n := omegaConfluentDistance_cast_pos u v p hne
      have hn : n ≠ 𝟘 := (ne_of_lt hnpos).symm
      have hscaled := TOField.mul_le_mul_of_nonneg_left
        (TOField.le_of_lt (TOField.inv_pos hnpos)) hbound
      rw [LocalStar.inv_mul_mul_self hn] at hscaled
      exact hscaled

end Rootless
end LocalStar
