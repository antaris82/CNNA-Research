import Rootless_Global.G31ConfluentOrderedPath
import Rootless_Global.G32FiniteSeriesVariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Signed primitive drops along the two arms of a certified path.  The
    left arm is traversed against the parent-to-child orientation, the
    right arm with it. -/
def omegaConfluentPathDrops (u v : OmegaNode TreeN.zero)
    (p : OmegaConfluentPath u v) (U : OmegaNode TreeN.zero → QStar) :
    List QStar :=
  appL (mapL (fun e => -omegaEdgeDrop TreeN.zero U e)
      (omegaUpEdges u p.leftLength))
    (mapL (omegaEdgeDrop TreeN.zero U)
      (omegaUpEdges v p.rightLength))

private theorem omegaSumMapped {α β : Type}
    (L : List α) (f : α → β) (g : β → QStar) :
    sumL (mapL f L) g = sumL L (fun x => g (f x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      change g (f x) + sumL (mapL f xs) g =
        g (f x) + sumL xs (fun y => g (f y))
      rw [ih]

private theorem omegaCountMapped {α β : Type}
    (L : List α) (f : α → β) :
    countL (mapL f L) = countL L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      change TreeN.succ (countL (mapL f xs)) = TreeN.succ (countL xs)
      rw [ih]

private theorem omegaCountApp {α : Type} (L R : List α) :
    countL (appL L R) = countL L + countL R := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      change TreeN.succ (countL (appL xs R)) =
        TreeN.succ (countL xs + countL R)
      rw [ih]

/-- A certified geodesic path has an explicit edge count, independently of
    the chosen potential. -/
theorem omegaConfluentPathDrops_count
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) :
    countL (omegaConfluentPathDrops u v p U) =
      omegaConfluentDistance p := by
  unfold omegaConfluentPathDrops omegaConfluentDistance
  rw [omegaCountApp, omegaCountMapped, omegaCountMapped,
    omegaUpEdges_count, omegaUpEdges_count]

/-- The signed drops telescope to the difference of the terminal values. -/
theorem omegaConfluentPathDrops_sum
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) :
    sumL (omegaConfluentPathDrops u v p U) (fun x => x) =
      U u + -U v := by
  unfold omegaConfluentPathDrops
  rw [sumL_appL, omegaSumMapped, omegaSumMapped, sumL_neg]
  calc
    -sumL (omegaUpEdges u p.leftLength) (omegaEdgeDrop TreeN.zero U) +
        sumL (omegaUpEdges v p.rightLength) (omegaEdgeDrop TreeN.zero U) =
      sumL (omegaUpEdges v p.rightLength) (omegaEdgeDrop TreeN.zero U) +
        -sumL (omegaUpEdges u p.leftLength) (omegaEdgeDrop TreeN.zero U) :=
      add_comm _ _
    _ = U u + -U v := omegaConfluentPath_drop_identity u v p U

/-- Squares are insensitive to traversal orientation: energy of the signed
    drop list equals the sum of the actual primitive edge costs. -/
theorem omegaConfluentPathDrops_energy
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) :
    sumL (omegaConfluentPathDrops u v p U) (fun x => x * x) =
      omegaEnergyOn TreeN.zero U
        (appL (omegaUpEdges u p.leftLength)
          (omegaUpEdges v p.rightLength)) := by
  unfold omegaConfluentPathDrops omegaEnergyOn
  rw [sumL_appL, sumL_appL, omegaSumMapped, omegaSumMapped]
  have hl : sumL (omegaUpEdges u p.leftLength)
      (fun e => (-omegaEdgeDrop TreeN.zero U e) *
        (-omegaEdgeDrop TreeN.zero U e)) =
        sumL (omegaUpEdges u p.leftLength)
          (omegaEdgeCost TreeN.zero U) := by
    apply sumL_congr
    intro e _
    unfold omegaEdgeCost
    exact neg_mul_neg _ _
  have hr : sumL (omegaUpEdges v p.rightLength)
      (fun e => omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero U e) =
        sumL (omegaUpEdges v p.rightLength)
          (omegaEdgeCost TreeN.zero U) := by
    rfl
  rw [hl, hr]

/-- Distinct terminals force strictly positive path length. -/
theorem omegaConfluentDistance_ne_zero
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) : omegaConfluentDistance p ≠ TreeN.zero := by
  intro hzero
  have hm : p.leftLength = TreeN.zero :=
    TreeN.eq_zero_of_add_eq_zero_left hzero
  have hn : p.rightLength = TreeN.zero :=
    TreeN.eq_zero_of_add_eq_zero_right hzero
  have hu : u = p.meet := by
    have h := p.leftAt
    rw [hm] at h
    exact h
  have hv : v = p.meet := by
    have h := p.rightAt
    rw [hn] at h
    exact h
  exact hne (hu.trans hv.symm)

/-- The finite signed path really has at least one voltage-drop entry
    for distinct terminals. -/
theorem omegaConfluentPathDrops_nonempty
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) (hne : u ≠ v) :
    ∃ d : QStar, InL d (omegaConfluentPathDrops u v p U) := by
  have hn := omegaConfluentDistance_ne_zero u v p hne
  cases hlist : omegaConfluentPathDrops u v p U with
  | nil =>
      have hc := omegaConfluentPathDrops_count u v p U
      rw [hlist] at hc
      exact (hn hc.symm).elim
  | cons d ds =>
      exact ⟨d, Or.inl rfl⟩

/-- Series-law lower bound on a certified path under the **explicit**
    no-duplicate-edges requirement.  The remaining primitive graph theorem
    is that the least-common-ancestor certificate implies this requirement;
    it is deliberately NOT inserted as an axiom. -/
theorem omegaCertifiedPath_series_lower
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hne : u ≠ v)
    (hnodup : NodupL (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength)))
    (hbound : omegaEnergyBound TreeN.zero U M) :
    natCast (omegaConfluentDistance p) *
      (omegaFiniteMean (omegaConfluentPathDrops u v p U) (fun x => x) *
        omegaFiniteMean (omegaConfluentPathDrops u v p U) (fun x => x)) ≤ M := by
  have hneList := omegaConfluentPathDrops_nonempty u v p U hne
  have hmean := omegaSeriesEnergy_lower
    (omegaConfluentPathDrops u v p U) hneList (fun x => x)
  rw [omegaConfluentPathDrops_count, omegaConfluentPathDrops_energy] at hmean
  exact TOField.le_trans hmean (hbound _ hnodup)

end Rootless
end LocalStar
