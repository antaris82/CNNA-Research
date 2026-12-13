import Rootless_Global.G40ConfluentTwoTerminalFreeResponse
import Rootless_Global.G26PrimitiveGradientUniqueness
import Rootless_Global.G23FiniteSaturationRigidity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Purely primitive global uniqueness of the arbitrary two-terminal free
    minimizer. The path saturation, strict finite series inequality and
    globally connected gradient rigidity replace the older chart proof. -/
theorem omegaFiniteFreeResponse_confluentPair_unique
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse [u, v] g U E) :
    U = omegaConfluentSeriesPotential u v p (g u) (g v) ∧
      E = omegaConfluentSeriesEnergy p (g u) (g v) := by
  let C := omegaConfluentSeriesPotential u v p (g u) (g v)
  let Ec := omegaConfluentSeriesEnergy p (g u) (g v)
  let F := appL (omegaUpEdges u p.leftLength)
    (omegaUpEdges v p.rightLength)
  let L := omegaConfluentPathDrops u v p U
  let n : QStar := natCast (omegaConfluentDistance p)
  let m : QStar := omegaFiniteMean L (fun x : QStar => x)
  let t : QStar := omegaConfluentSeriesSlope p (g u) (g v)
  have hC : OmegaFiniteFreeResponse [u, v] g C Ec :=
    omegaFiniteFreeResponse_confluentPair u v p hne g
  have hE : E = Ec :=
    TOField.le_antisymm
      (hU.2.2 C Ec hC.1 hC.2.1)
      (hC.2.2 U E hU.1 hU.2.1)
  have hnpos : 𝟘 < n := omegaConfluentDistance_cast_pos u v p hne
  have hn : n ≠ 𝟘 := (ne_of_lt hnpos).symm
  have hL : ∃ x : QStar, InL x L :=
    omegaConfluentPathDrops_nonempty u v p U hne
  have hDelta := omegaConfluentPath_drop_eq_count_mul_mean u v p U hne
  have hGu : U u = g u := hU.1 u (Or.inl rfl)
  have hGv : U v = g v := hU.1 v (Or.inr (Or.inl rfl))
  rw [hGu, hGv] at hDelta
  have hmul : n * m = g u + -g v := hDelta.symm
  have hmt : m = t := by
    have hh := congrArg (fun x : QStar => inv n * x) hmul
    rw [LocalStar.inv_mul_mul_self hn] at hh
    exact hh
  have hseries : n * (m * m) = Ec := by
    rw [hmt]
    exact omegaConfluentSeriesEnergy_eq_length_times_slope u v p hne (g u) (g v)
  have hLower := omegaSeriesEnergy_lower L hL (fun x : QStar => x)
  change natCast (countL (omegaConfluentPathDrops u v p U)) * (m * m) ≤
    sumL (omegaConfluentPathDrops u v p U) (fun x : QStar => x * x) at hLower
  rw [omegaConfluentPathDrops_count u v p U] at hLower
  rw [omegaConfluentPathDrops_energy] at hLower
  have hPathBound : omegaEnergyOn TreeN.zero U F ≤ E :=
    hU.2.1 F (omegaConfluentPath_edges_nodup u v p)
  have hPathLower : Ec ≤ omegaEnergyOn TreeN.zero U F := by
    rw [← hseries]
    exact hLower
  have hSat : omegaEnergyOn TreeN.zero U F = E :=
    (TOField.le_antisymm (by rw [hE] at hPathBound; exact hPathBound)
      hPathLower).trans hE.symm
  have hSeriesEq : sumL L (fun x : QStar => x * x) =
      natCast (countL L) * (m * m) := by
    have hc : countL L = omegaConfluentDistance p :=
      omegaConfluentPathDrops_count u v p U
    rw [hc]
    have he := omegaConfluentPathDrops_energy u v p U
    rw [hSat, hE] at he
    exact he.trans hseries.symm
  have hEqualDrops : ∀ x : QStar, InL x L → x = t := by
    intro x hx
    exact (omegaSeriesEnergy_equality_rigidity L hL
      (fun z : QStar => z) hSeriesEq x hx).trans hmt
  have hInside : ∀ e : OmegaOrientedEdge TreeN.zero, InL e F →
      omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero C e := by
    intro e he
    cases inL_appL_cases (omegaUpEdges u p.leftLength)
        (omegaUpEdges v p.rightLength) he with
    | inl hl =>
        have hmember : InL (-omegaEdgeDrop TreeN.zero U e) L :=
          inL_appL_left _ (inL_mapL (fun f => -omegaEdgeDrop TreeN.zero U f) hl)
        have hs : -omegaEdgeDrop TreeN.zero U e = t :=
          hEqualDrops _ hmember
        have hu : omegaEdgeDrop TreeN.zero U e = -t := by
          have hh := congrArg (fun x : QStar => -x) hs
          rw [neg_neg] at hh
          exact hh
        rw [hu]
        exact (omegaConfluentWeightedPotential_leftDrop u v p (g u) t e hl).symm
    | inr hr =>
        have hmember : InL (omegaEdgeDrop TreeN.zero U e) L :=
          inL_appL_right _ (inL_mapL (omegaEdgeDrop TreeN.zero U) hr)
        have hu : omegaEdgeDrop TreeN.zero U e = t :=
          hEqualDrops _ hmember
        rw [hu]
        exact (omegaConfluentWeightedPotential_rightDrop u v p (g u) t e hr).symm
  have hOutU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘 := by
    intro e he
    exact omegaEnergyBound_saturated_exterior_zero TreeN.zero U E F
      (omegaConfluentPath_edges_nodup u v p) hU.2.1 hSat e he
  have hOutC : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero C e = 𝟘 := by
    intro e he
    exact omegaConfluentWeightedPotential_exteriorDrop u v p (g u) t e he
  have hAnchor : U u = C u := hGu.trans (hC.1 u (Or.inl rfl)).symm
  constructor
  · exact omegaPotential_eq_of_finite_support_drops U C u F hAnchor
      hInside hOutU hOutC
  · exact hE

/-- The independent two-terminal free response exists uniquely for any
    pair of distinct Ω-vertices. It does not rely on LocalStar/Charts. -/
theorem omegaConfluentPair_exists_unique
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (hne : u ≠ v) (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar, ∃ E : QStar,
      OmegaFiniteFreeResponse [u, v] g U E ∧
      ∀ V M, OmegaFiniteFreeResponse [u, v] g V M →
        V = U ∧ M = E := by
  refine ⟨omegaConfluentSeriesPotential u v p (g u) (g v),
    omegaConfluentSeriesEnergy p (g u) (g v),
    omegaFiniteFreeResponse_confluentPair u v p hne g, ?_⟩
  intro V M hV
  exact omegaFiniteFreeResponse_confluentPair_unique u v p hne g V M hV

end Rootless
end LocalStar
