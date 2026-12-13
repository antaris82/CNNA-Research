import Rootless_Global.G35ConfluentPathNoRepeat
import Rootless_Global.G33ConfluentPathEnergy
import Rootless_Global.G23FiniteSaturationRigidity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The primitive global series bound on a certified two-terminal path now
    follows without assuming that its edges are pairwise distinct. -/
theorem omegaConfluentPath_series_lower
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hne : u ≠ v) (hbound : omegaEnergyBound TreeN.zero U M) :
    natCast (omegaConfluentDistance p) *
      (omegaFiniteMean (omegaConfluentPathDrops u v p U) (fun x => x) *
        omegaFiniteMean (omegaConfluentPathDrops u v p U) (fun x => x)) ≤ M := by
  exact omegaCertifiedPath_series_lower u v p U M hne
    (omegaConfluentPath_edges_nodup u v p) hbound

/-- The primitive voltage drop between terminals equals the sum of their
    signed edge drops, equivalently the number of edges times their mean. -/
theorem omegaConfluentPath_drop_eq_count_mul_mean
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) (hne : u ≠ v) :
    U u + -U v =
      natCast (omegaConfluentDistance p) *
        omegaFiniteMean (omegaConfluentPathDrops u v p U) (fun x => x) := by
  let L := omegaConfluentPathDrops u v p U
  have hL : ∃ x : QStar, InL x L :=
    omegaConfluentPathDrops_nonempty u v p U hne
  have hn : (natCast (countL L) : QStar) ≠ 𝟘 :=
    (ne_of_lt (omegaFiniteCountPositive L hL)).symm
  have hm : natCast (countL L) * omegaFiniteMean L (fun x => x) =
      sumL L (fun x => x) := by
    unfold omegaFiniteMean
    rw [← mul_assoc, LocalStar.mul_inv_self hn, one_mul]
  change natCast (countL (omegaConfluentPathDrops u v p U)) *
    omegaFiniteMean (omegaConfluentPathDrops u v p U) (fun x => x) =
      sumL (omegaConfluentPathDrops u v p U) (fun x => x) at hm
  rw [omegaConfluentPathDrops_count u v p U,
    omegaConfluentPathDrops_sum u v p U] at hm
  exact hm.symm

/-- An energy bound for the *entire* infinitely branching Ω-tree imposes
    the length-weighted two-terminal inequality. The length is derived
    from the primitive confluent path certificate, not an input weight. -/
theorem omegaConfluentPath_square_le_distance_mul_energy
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hne : u ≠ v) (hbound : omegaEnergyBound TreeN.zero U M) :
    (U u + -U v) * (U u + -U v) ≤
      natCast (omegaConfluentDistance p) * M := by
  let n : QStar := natCast (omegaConfluentDistance p)
  let m : QStar := omegaFiniteMean (omegaConfluentPathDrops u v p U)
    (fun x => x)
  have hdelta : U u + -U v = n * m :=
    omegaConfluentPath_drop_eq_count_mul_mean u v p U hne
  have hlower : n * (m * m) ≤ M :=
    omegaConfluentPath_series_lower u v p U M hne hbound
  have hn : 𝟘 ≤ n := natCast_nonneg (omegaConfluentDistance p)
  have hmul : n * (n * (m * m)) ≤ n * M :=
    TOField.mul_le_mul_of_nonneg_left hn hlower
  calc
    (U u + -U v) * (U u + -U v) = (n * m) * (n * m) := by
      rw [hdelta]
    _ = n * (m * (n * m)) := mul_assoc n m (n * m)
    _ = n * ((m * n) * m) := by rw [← mul_assoc m n m]
    _ = n * ((n * m) * m) := by rw [mul_comm m n]
    _ = n * (n * (m * m)) := by rw [mul_assoc n m m]
    _ ≤ n * M := hmul

/-- Once the primitive path itself exhausts a global energy bound,
    every other primitive edge has exactly zero voltage drop. -/
theorem omegaConfluentPath_saturated_exterior_zero
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hbound : omegaEnergyBound TreeN.zero U M)
    (hsat : omegaEnergyOn TreeN.zero U
      (appL (omegaUpEdges u p.leftLength)
        (omegaUpEdges v p.rightLength)) = M)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength))) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  exact omegaEnergyBound_saturated_exterior_zero TreeN.zero U M
    (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength))
    (omegaConfluentPath_edges_nodup u v p) hbound hsat e he

end Rootless
end LocalStar
