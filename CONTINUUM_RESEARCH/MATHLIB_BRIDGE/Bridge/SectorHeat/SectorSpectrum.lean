import Bridge.SectorHeat.SectorForm
import Bridge.SectorHeat.SectorHeat
-- CL-36 (claim f199aac10b254d3bb495abcad57cce35): accepted candidate file candidates/CL-36/f199aac10b254d3bb495abcad57cce35/SectorSpectrum.lean, body verbatim; integrated as comparison module Bridge.SectorHeat.SectorSpectrum.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open MeasureTheory CNNAComparison Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CL36Sector

noncomputable section

variable (q : ℕ) [NeZero q]

theorem cylinderDetail_mem (n : ℕ) (f : SectorL2 q) :
    cylinderDetail q n f ∈ cylinderSpace q (n+1) :=
    Submodule.sub_mem _ (cylinderAverage_mem q (n+1) f)
        (cylinderSpace_le q (Nat.le_succ n) (cylinderAverage_mem q n f))

theorem cylinderVariance_step (n : ℕ) (f : SectorL2 q) :
    cylinderVariance q n f = ‖cylinderDetail q n f‖^2 + cylinderVariance q (n+1) f := by
    have h := (cylinderSpace q (n+1)).starProjection_inner_eq_zero f (cylinderDetail q n f)
        (cylinderDetail_mem q n f)
    change inner ℝ (f - cylinderAverage q (n+1) f) (cylinderDetail q n f) = 0 at h
    have he : f - cylinderAverage q n f =
        (f - cylinderAverage q (n+1) f) + cylinderDetail q n f := by
        change _ = (f - cylinderAverage q (n+1) f) + (cylinderAverage q (n+1) f - cylinderAverage q n f)
        abel
    unfold cylinderVariance
    rw [cylinderResidual_apply,cylinderResidual_apply,he,norm_add_sq_real,h]
    ring

theorem cylinderVariance_tail_hasSum (n : ℕ) (f : SectorL2 q) :
    HasSum (fun k : ℕ => ‖cylinderDetail q (n+k) f‖^2) (cylinderVariance q n f) := by
    have ht : Tendsto (fun k => cylinderVariance q (n+k) f) atTop (𝓝 0) := by
        have ha : Tendsto (fun k : ℕ => n+k) atTop atTop := by
            apply tendsto_atTop.mpr
            intro b
            exact eventually_atTop.mpr ⟨b,fun k hk => by omega⟩
        have h := (tendsto_iff_norm_sub_tendsto_zero.mp (cylinderAverage_tendsto q f)).comp ha
        have hp := h.pow 2
        simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hp
        refine hp.congr (fun k => ?_)
        change ‖cylinderAverage q (n+k) f - f‖^2 = _
        rw [norm_sub_rev]
        rfl
    have htelescope (m : ℕ) : (∑ k ∈ Finset.range m, ‖cylinderDetail q (n+k) f‖^2) +
        cylinderVariance q (n+m) f = cylinderVariance q n f := by
        induction m with
        | zero => rw [Finset.range_zero,Finset.sum_empty,zero_add,Nat.add_zero]
        | succ m ih =>
            rw [Finset.sum_range_succ, add_assoc,
              show n+(m+1) = n+m+1 by omega,← cylinderVariance_step q (n+m) f]
            exact ih
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).mpr
    have hc : Tendsto (fun _ : ℕ => cylinderVariance q n f) atTop (𝓝 (cylinderVariance q n f)) :=
        tendsto_const_nhds
    have h := hc.sub ht
    rw [sub_zero] at h
    exact h.congr (fun m => sub_eq_iff_eq_add.mpr (htelescope m).symm)

private theorem ennreal_tail_inclusion (n : ℕ) (u : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, u (n+k)) = ∑' k : ℕ, if n ≤ k then u k else 0 := by
    let a (k : ℕ) := if n ≤ k then u k else 0
    have hz : (∑ k ∈ Finset.range n, a k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hk))
    have hs : HasSum (fun k : ℕ => a (k+n)) (∑' k : ℕ, a (k+n)) := ENNReal.summable.hasSum
    have ht := HasSum.sum_range_add (f := a) (k := n) hs
    rw [hz,zero_add] at ht
    calc
      _ = ∑' k : ℕ, a (k+n) := by
          apply tsum_congr
          intro k
          change _ = if n ≤ k+n then u (k+n) else 0
          rw [ite_eq_left (by omega : n ≤ k+n),Nat.add_comm k n]
      _ = _ := ht.tsum_eq.symm

theorem cylinderVariance_tail (n : ℕ) (f : SectorL2 q) :
    ENNReal.ofReal (cylinderVariance q n f) =
      ∑' k : ℕ, if n ≤ k then ENNReal.ofReal (‖cylinderDetail q k f‖^2) else 0 := by
    let a (k : ℕ) : ℝ := ‖cylinderDetail q k f‖^2
    have hs : HasSum (fun k : ℕ => a (n+k)) (cylinderVariance q n f) :=
      cylinderVariance_tail_hasSum q n f
    calc
      _ = ENNReal.ofReal (∑' k : ℕ, a (n+k)) := congrArg ENNReal.ofReal hs.tsum_eq.symm
      _ = ∑' k : ℕ, ENNReal.ofReal (a (n+k)) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable
      _ = _ := ennreal_tail_inclusion n (fun k => ENNReal.ofReal (a k))

theorem sectorFormEnergy_spectral (f : SectorL2 q) :
    sectorFormEnergy q f = ∑' k, ENNReal.ofReal (boundaryRate (q : ℝ) k * ‖cylinderDetail q k f‖^2) := by
    calc
      _ = ∑' n, ENNReal.ofReal (formIncrement q n) *
          (∑' k, if n ≤ k then ENNReal.ofReal (‖cylinderDetail q k f‖^2) else 0) := by
          unfold sectorFormEnergy
          apply tsum_congr
          intro n
          rw [ENNReal.ofReal_mul (formIncrement_nonneg q n),cylinderVariance_tail]
      _ = ∑' k, ∑' n, ENNReal.ofReal (formIncrement q n) *
          (if n ≤ k then ENNReal.ofReal (‖cylinderDetail q k f‖^2) else 0) := by
          calc
            _ = ∑' n, ∑' k, ENNReal.ofReal (formIncrement q n) *
                (if n ≤ k then ENNReal.ofReal (‖cylinderDetail q k f‖^2) else 0) :=
              tsum_congr (fun _ => ENNReal.tsum_mul_left.symm)
            _ = _ := ENNReal.tsum_comm
      _ = _ := by
          apply tsum_congr
          intro k
          let d := ENNReal.ofReal (‖cylinderDetail q k f‖^2)
          have he (n : ℕ) : ENNReal.ofReal (formIncrement q n) *
              (if n ≤ k then d else 0) = (if n ≤ k then ENNReal.ofReal (formIncrement q n) else 0) * d := by
              by_cases h : n ≤ k
              · rw [ite_eq_left h,ite_eq_left h]
              · rw [ite_eq_right h,ite_eq_right h,mul_zero,zero_mul]
          change (∑' n, ENNReal.ofReal (formIncrement q n) * (if n ≤ k then d else 0)) = _
          rw [show (fun n => ENNReal.ofReal (formIncrement q n) *
                (if n ≤ k then d else 0)) = _ from funext he,ENNReal.tsum_mul_right]
          have hn : (∑' n, if n ≤ k then ENNReal.ofReal (formIncrement q n) else 0) =
              ENNReal.ofReal (boundaryRate (q : ℝ) k) := by
              rw [tsum_eq_sum (s := Finset.range (k+1)) (fun n hn => ite_eq_right
                (fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))))]
              have he' : (∑ n ∈ Finset.range (k+1), if n ≤ k then ENNReal.ofReal (formIncrement q n) else 0) =
                ∑ n ∈ Finset.range (k+1), ENNReal.ofReal (formIncrement q n) := by
                exact Finset.sum_congr rfl (fun n hn => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
              rw [he',← ENNReal.ofReal_sum_of_nonneg (fun n _ => formIncrement_nonneg q n),
                formIncrement_telescope]
          rw [hn]
          have hQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
          exact (ENNReal.ofReal_mul (boundary_rate_nonneg hQ k)).symm

end
end CL36Sector
