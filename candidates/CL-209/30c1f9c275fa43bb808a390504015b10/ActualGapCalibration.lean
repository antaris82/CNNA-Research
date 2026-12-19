import ActualVacuumBand
import Phase3_0204.FoilO6EnergyGaps
import TreeAnalysis.DyadicPrecision

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ActualGapCalibration
open Energy FTree Ground
open ActualVacuumBand

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar

def halfSpread (r : QStar) (m : TreeN) : QStar := inv (natCast m) * (r+r)

def firstRate (r : QStar) (m : TreeN) : QStar := (r+r) + -halfSpread r m

def nextRate (r : QStar) (m : TreeN) : QStar :=
  firstRate r m + -(halfSpread r m + halfSpread r m)

def bestRate (r : QStar) (m : TreeN) : QStar := firstRate r m + -halfSpread r m

def fits (ω g ε : QStar) : Prop := ω ≤ g+ε ∧ g ≤ ω+ε

private theorem count_zero : ffO6LadderCount o = (𝟘 : F) := ofQ_zero

private theorem count_one : ffO6LadderCount (s o) = (𝟙 : F) := by
  change ofQ (natCast (K := QStar) TreeN.one) = _
  rw [natCast_one, ofQ_one]

private theorem count_two : ffO6LadderCount (s (s o)) = (𝟙 : F) + 𝟙 := by
  change ofQ (natCast (K := QStar) (TreeN.one + TreeN.one)) = _
  rw [natCast_add, natCast_one, ofQ_add, ofQ_one]

private theorem two_units (r : QStar) : (𝟙+𝟙)*r = r+r := by
  rw [right_distrib, one_mul]

theorem actual_first_gap (r : QStar) (m : TreeN) (hm : TreeN.PathLT o m) :
    ffO6TaperGap (ofQ r) m o = ofQ (firstRate r m) := by
  rw [ff_o6_taper_gap_formula _ _ _ hm, count_zero, count_one, add_zero, add_zero]
  unfold ffO6WindowReciprocal firstRate halfSpread
  rw [← ofQ_one, ← ofQ_add, ← ofQ_add, ← ofQ_mul, ← ofQ_mul, ← ofQ_neg, ← ofQ_add,
    mul_assoc, two_units]

private theorem scaled_next (z r : QStar) :
    z * (((𝟙+𝟙)+(𝟙+𝟙))+(𝟙+𝟙))*r = (z*(r+r)) + ((z*(r+r))+(z*(r+r))) := by
  let z₀ := PolyId.PE.var o
  let r₀ := PolyId.PE.var TreeN.one
  let t := PolyId.PE.one + PolyId.PE.one
  exact PolyId.polyCheck_sound (ρ := PolyId.lookup [z,r])
    (e₁ := z₀ * ((t+t)+t) * r₀)
    (e₂ := (z₀*(r₀+r₀)) + ((z₀*(r₀+r₀))+(z₀*(r₀+r₀)))) (by decide +kernel)

theorem actual_next_gap (r : QStar) (m : TreeN) (hm : TreeN.PathLT o m) :
    ffO6TaperGap (ofQ r) m (s o) = ofQ (nextRate r m) := by
  rw [ff_o6_taper_gap_formula _ _ _ hm, count_one, count_two]
  unfold ffO6WindowReciprocal nextRate firstRate halfSpread
  rw [← ofQ_one, ← ofQ_add, ← ofQ_add, ← ofQ_add, ← ofQ_add,
    ← ofQ_mul, ← ofQ_mul, ← ofQ_neg, ← ofQ_add, scaled_next, neg_add, ← add_assoc]

theorem first_rate_unique (r ω : QStar) (m : TreeN) (hm : TreeN.PathLT o m) :
    ofQ ω = ffO6TaperGap (ofQ r) m o ↔ ω = firstRate r m := by
  rw [actual_first_gap r m hm]
  exact ⟨ofQ_injective, congrArg ofQ⟩

private theorem spread_nonneg (r : QStar) (m : TreeN) (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) :
    𝟘 ≤ halfSpread r m :=
  TOField.mul_nonneg (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos hm)))
    (TOField.add_le_add hr hr |> fun h => by rw [zero_add] at h; exact h)

private theorem spread_pos (r : QStar) (m : TreeN) (hr : 𝟘 < r) (hm : TreeN.PathLT o m) :
    𝟘 < halfSpread r m := by
  apply TOField.mul_pos (TOField.inv_pos (TOField.natCast_pos hm))
  exact TOField.lt_of_lt_of_le hr (TOField.le_add_of_nonneg_right (TOField.le_of_lt hr))

theorem common_rate_error_bound (r ω ε : QStar) (m : TreeN)
    (h₀ : fits ω (firstRate r m) ε) (h₁ : fits ω (nextRate r m) ε) :
    halfSpread r m ≤ ε := by
  have ht := TOField.le_trans h₀.2 (TOField.add_le_add_right ε h₁.1)
  rw [add_assoc] at ht
  have hgap : nextRate r m + (halfSpread r m + halfSpread r m) = firstRate r m := by
    unfold nextRate
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [← hgap] at ht
  have hb := TOField.le_of_add_le_add_left ht
  apply TOField.le_of_not_lt
  intro hn
  have h₀ := TOField.add_lt_add_right ε hn
  have h₁ := TOField.add_lt_add_left (halfSpread r m) hn
  exact (TOField.lt_of_lt_of_le (TOField.lt_trans h₀ h₁) hb) (TOField.le_refl _)

theorem best_rate_attains_bound (r : QStar) (m : TreeN) (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) :
    fits (bestRate r m) (firstRate r m) (halfSpread r m) ∧
    fits (bestRate r m) (nextRate r m) (halfSpread r m) := by
  let d := halfSpread r m
  have hd : 𝟘 ≤ d := spread_nonneg r m hr hm
  have hb : bestRate r m + d = firstRate r m := by
    unfold bestRate
    rw [add_assoc, neg_add_cancel, add_zero]
  have hc : nextRate r m + d = bestRate r m := by
    unfold nextRate bestRate
    rw [neg_add, add_assoc, add_assoc (-d), neg_add_cancel, add_zero]
  have hb' : bestRate r m ≤ firstRate r m := hb ▸ TOField.le_add_of_nonneg_right hd
  have hc' : nextRate r m ≤ bestRate r m := hc ▸ TOField.le_add_of_nonneg_right hd
  exact ⟨⟨TOField.le_trans hb' (TOField.le_add_of_nonneg_right hd), TOField.le_of_eq hb.symm⟩,
    ⟨TOField.le_of_eq hc.symm, TOField.le_trans hc' (TOField.le_add_of_nonneg_right hd)⟩⟩

theorem no_exact_common_energy_rate (r ω : QStar) (m : TreeN)
    (hr : 𝟘 < r) (hm : TreeN.PathLT (s o) m) :
    ¬ (ofQ ω = ffO6TaperGap (ofQ r) m o ∧ ofQ ω = ffO6TaperGap (ofQ r) m (s o)) := by
  have hm₀ := TreeN.lt_trans (TreeN.zero_lt_succ o) hm
  rw [actual_first_gap r m hm₀, actual_next_gap r m hm₀]
  intro h
  have he (g : QStar) (hω : ω = g) : fits ω g 𝟘 := by
    rw [hω, fits, add_zero]
    exact ⟨TOField.le_refl _,TOField.le_refl _⟩
  exact spread_pos r m hr hm₀ (common_rate_error_bound r ω 𝟘 m
    (he _ (ofQ_injective h.1)) (he _ (ofQ_injective h.2)))

theorem dyadic_first_rate_error (r : QStar) (m k : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLE (twoPow (s k)) m) :
    (r+r) + -firstRate r m ≤ r * eps k := by
  have hr₂ : (𝟘 : QStar) ≤ r+r := TOField.nonneg_add _ _
    (TOField.nonneg_of_zero_le hr) (TOField.nonneg_of_zero_le hr) |> TOField.zero_le_of_nonneg
  have hi : inv (natCast m : QStar) ≤ eps (s k) :=
    TOField.inv_le_inv (TOField.natCast_twoPow_pos (s k)) (TOField.natCast_le hm)
  have he := TOField.mul_le_mul_of_nonneg_right hr₂ hi
  have hs : (r+r)*eps (s k) = r*eps k := by
    rw [right_distrib, ← left_distrib, eps_succ_add]
  rw [mul_comm (eps (s k)) (r+r), hs] at he
  unfold firstRate
  rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  exact he

theorem actual_vacuum_at_first_rate (p : N) (g : FFLateralSite) (r : QStar) (m k : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hk : TreeN.PathLT (s o) k) :
    calibratedCut p g k (firstRate r m) (signal p g r m) =
      omegaHaarCompletion_scale p (ffO6TaperGap (ofQ r) m o) (signal p g r m) ∧
      omegaHaarCompletion_energy p (signal p g r m) = ofQ r := by
  obtain ⟨_, hc, _, he⟩ := vacuum_atom_data p g r (firstRate r m) m k hr hm hk
  rw [actual_first_gap r m hm]
  exact ⟨hc,he⟩

theorem first_rate_ge_r (r : QStar) (m : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLE (twoPow (s o)) m) : r ≤ firstRate r m := by
  have he := dyadic_first_rate_error r m o hr hm
  rw [eps_zero, mul_one] at he
  have h := TOField.add_le_add_right (firstRate r m) he
  rw [add_assoc, neg_add_cancel, add_zero] at h
  exact TOField.le_of_add_le_add_left h

theorem best_rate_nonneg (r : QStar) (m : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLE (twoPow (s o)) m) : 𝟘 ≤ bestRate r m := by
  have h := dyadic_first_rate_error r m o hr hm
  rw [eps_zero, mul_one] at h
  unfold firstRate at h
  rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add] at h
  change TOField.Nonneg (bestRate r m + -𝟘)
  rw [neg_zero, add_zero, bestRate, firstRate, add_assoc, ← neg_add]
  exact TOField.add_le_add h h

def calibratedLevel (p : N) (g : FFLateralSite) (k j : TreeN) (ω : QStar) : F :=
    omegaHaarCompletion_pair p (ffLateralOut p g j) (calibratedCut p g k ω (ffLateralOut p g j))

private theorem calibrated_level (p : N) (g : FFLateralSite) (k j : TreeN) (ω : QStar)
    (hj : TreeN.PathLT j k) : calibratedLevel p g k j ω = ofQ ω * ffO6LadderCount j := by
  unfold calibratedLevel calibratedCut
  rw [r181AlgebraScale_rep, (PaperG.Dynamics.clockCut_mode p g k j).2 hj,
    omegaHaarCompletion_scale_mul, omegaHaarCompletion_pair_scale_right,
    ff_o6_lateral_unit, mul_one]

theorem actual_count_has_one_gap (p : N) (g : FFLateralSite) (k j : TreeN) (ω : QStar)
    (hj : TreeN.PathLT (s j) k) :
    calibratedLevel p g k (s j) ω + -calibratedLevel p g k j ω = ofQ ω := by
  rw [calibrated_level p g k _ ω hj,
    calibrated_level p g k _ ω (TreeN.lt_trans (TreeN.lt_succ_self j) hj)]
  have he : ffO6LadderCount (s j) = 𝟙 + ffO6LadderCount j := by
    change ofQ ((𝟙 : QStar) + natCast j) = _
    rw [ofQ_add, ofQ_one]
    rfl
  rw [he, left_distrib, mul_one, add_assoc, add_neg_cancel, add_zero]

theorem actual_count_cannot_match_both (p : N) (g : FFLateralSite) (r ω : QStar) (m k : TreeN)
    (hr : 𝟘 < r) (hm : TreeN.PathLT (s o) m) (hk : TreeN.PathLT (s (s o)) k) :
    ¬ (calibratedLevel p g k (s o) ω + -calibratedLevel p g k o ω = ffO6TaperGap (ofQ r) m o ∧
       calibratedLevel p g k (s (s o)) ω + -calibratedLevel p g k (s o) ω =
         ffO6TaperGap (ofQ r) m (s o)) := by
  rw [actual_count_has_one_gap p g k o ω (TreeN.lt_trans (TreeN.lt_succ_self _) hk),
    actual_count_has_one_gap p g k (s o) ω hk]
  exact no_exact_common_energy_rate r ω m hr hm
theorem nonnegative_rate_has_optimal_tolerance (r ε : QStar) (m : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLE (twoPow (s o)) m) :
    (∃ ω : QStar, 𝟘 ≤ ω ∧ fits ω (firstRate r m) ε ∧ fits ω (nextRate r m) ε) ↔
      halfSpread r m ≤ ε := by
  constructor
  · intro h
    obtain ⟨ω, _, h₀, h₁⟩ := h
    exact common_rate_error_bound r ω ε m h₀ h₁
  · intro he
    have hm₀ := TreeN.lt_of_lt_of_le (twoPow_pos (s o)) hm
    have hf := best_rate_attains_bound r m hr hm₀
    have grow (q : QStar) (h : fits (bestRate r m) q (halfSpread r m)) :
        fits (bestRate r m) q ε :=
      ⟨TOField.le_trans h.1 (TOField.add_le_add_left _ he),
       TOField.le_trans h.2 (TOField.add_le_add_left _ he)⟩
    exact ⟨bestRate r m, best_rate_nonneg r m hr hm, grow _ hf.1, grow _ hf.2⟩

theorem first_minus_next (r : QStar) (m : TreeN) :
    firstRate r m + -nextRate r m = halfSpread r m + halfSpread r m := by
  unfold nextRate
  rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
end LocalStar.Rootless.ActualGapCalibration
#print axioms LocalStar.Rootless.ActualGapCalibration.actual_first_gap
#print axioms LocalStar.Rootless.ActualGapCalibration.actual_next_gap
#print axioms LocalStar.Rootless.ActualGapCalibration.first_rate_unique
#print axioms LocalStar.Rootless.ActualGapCalibration.common_rate_error_bound
#print axioms LocalStar.Rootless.ActualGapCalibration.best_rate_attains_bound
#print axioms LocalStar.Rootless.ActualGapCalibration.no_exact_common_energy_rate
#print axioms LocalStar.Rootless.ActualGapCalibration.dyadic_first_rate_error
#print axioms LocalStar.Rootless.ActualGapCalibration.actual_vacuum_at_first_rate
#print axioms LocalStar.Rootless.ActualGapCalibration.first_rate_ge_r
#print axioms LocalStar.Rootless.ActualGapCalibration.best_rate_nonneg
#print axioms LocalStar.Rootless.ActualGapCalibration.actual_count_has_one_gap
#print axioms LocalStar.Rootless.ActualGapCalibration.actual_count_cannot_match_both
#print axioms LocalStar.Rootless.ActualGapCalibration.nonnegative_rate_has_optimal_tolerance
#print axioms LocalStar.Rootless.ActualGapCalibration.first_minus_next
