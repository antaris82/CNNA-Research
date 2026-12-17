import Bridge.PairDefect.OmegaRealCarrier
import Rootless_Global.G548HaarCompletionDiagonal
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/19284977f6fd498fa0103264a2d2f65a/ActualCoreComplete.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.ActualCoreComplete.
-- No import line was renamed; all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TField TOField TreeR
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.CL72Density

open OmegaPair Filter Topology

local notation "N" => OmegaNode TreeN.zero
local notation "V" => RealCore
local notation "P" => omegaHaarNamedEnergyCompletion_pinned
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference

theorem actual_dist_sq_eq_energy (p : N) (x y : V p) :
        dist x y ^ 2 = realValue (E p (D p x y)) := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    change realValue (omegaHaarCompletion_pair p (D p x y) (D p x y)) = _
    rw [omegaHaarCompletion_pair_self]

private theorem eps_real_pos (k : TreeN) : 0 < rationalValue (eps (K := QStar) k) := by
    have e := (rational_lt _ _).mp (eps_pos (K := QStar) k)
    rwa [rational_zero] at e

theorem actual_core_tendsto_of_native (p : N) (u : TreeN → V p) (L : V p)
        (h : OmegaHaarCompletionConverges p u L) :
        Tendsto (fun n : ℕ => u (path n)) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k,hk⟩ := precision_cofinal (ε^2) (sq_pos_of_pos hε)
    obtain ⟨m₀,hN⟩ := h k
    refine ⟨count m₀, fun n hn => ?_⟩
    have hn' : TreeN.PathLE m₀ (path n) := (count_le _ _).mpr (by rwa [count_path])
    have he : E p (D p L (u (path n))) ≤ TreeR.ofQ (eps (K := QStar) k) := by
        apply (omegaHaarCompletion_energy_exact p _).2
        intro a ha
        obtain ⟨F,hF,rfl⟩ := ha
        rw [omegaHaarCompletion_difference_pinned]
        exact hN _ hn' F hF
    have he' := (real_le _ _).mp he
    rw [← actual_dist_sq_eq_energy, real_ofQ] at he'
    rw [_root_.dist_comm]
    have hpos : 0 ≤ dist L (u (path n)) := dist_nonneg
    nlinarith

theorem actual_real_core_complete (p : N) : CompleteSpace (V p) := by
    classical
    apply Metric.complete_of_convergent_controlled_sequences
        (fun n => Real.sqrt (rationalValue (eps (K := QStar) (path n))))
        (fun n => Real.sqrt_pos.2 (eps_real_pos (path n)))
    intro u hu
    let a : TreeN → V p := fun n => u (count n)
    have h : OmegaPinnedRealEnergyCauchy (fun n => P p (a n)) id := by
        intro k n m hn hm F hF
        have hdist := hu (count k) (count n) (count m) ((count_le _ _).mp hn) ((count_le _ _).mp hm)
        rw [path_count] at hdist
        have hel : realValue (E p (D p (a n) (a m))) ≤ rationalValue (eps (K := QStar) k) := by
            rw [← actual_dist_sq_eq_energy]
            change dist (u (count n)) (u (count m)) ^ 2 ≤ rationalValue (eps (K := QStar) k)
            nlinarith [dist_nonneg (x := u (count n)) (y := u (count m)),
                Real.sqrt_nonneg (rationalValue (eps (K := QStar) k)),
                Real.sq_sqrt (eps_real_pos k).le]
        have he : E p (D p (a n) (a m)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
            apply (real_le _ _).mpr
            rw [real_ofQ]
            exact hel
        have hh := (omegaHaarCompletion_energy_exact p (D p (a n) (a m))).1 _
            ⟨F,hF,rfl⟩
        rw [omegaHaarCompletion_difference_pinned] at hh
        exact TreeR.le_trans hh he
    have hB (n : TreeN) : ∃ b : OmegaHaarNamedEnergyCauchy p, omegaHaarNamedEnergy_class p b = a n :=
        Quotient.exists_rep (a n)
    choose b hb using hB
    obtain ⟨L,hL⟩ := omegaHaarCompletion_complete_of_named p a id h b hb
    refine ⟨L, ?_⟩
    simpa only [a, count_path] using actual_core_tendsto_of_native p a L hL

end CNNAComparison.CL72Density

#print axioms CNNAComparison.CL72Density.actual_dist_sq_eq_energy
#print axioms CNNAComparison.CL72Density.actual_core_tendsto_of_native
#print axioms CNNAComparison.CL72Density.actual_real_core_complete
