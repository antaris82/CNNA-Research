import Bridge.TimeRefinement.Sharp
import Bridge.InverseHaar.InverseHaarNativeBinding
import Bridge.ExactScalarPorts
import Phase3_0100.CompletedGroup
import Bridge.FiniteIndexPort
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate ActualModes.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.ActualModes.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison
open CNNAComparison.IndexPort (decode)
open Filter
open scoped ENNReal Topology

namespace CNNA.P72

private theorem inv_real (a : QStar) (h : rationalValue a ≠ 0) :
    rationalValue (TField.inv a) = (rationalValue a)⁻¹ := by
    have ha : a ≠ @CSR.zero QStar _ := fun e => h (e ▸ rational_zero)
    have he := congrArg rationalValue (TField.mul_inv_cancel' ha)
    rw [rational_mul, rational_one] at he
    exact (eq_div_iff h).mpr (mul_comm _ _ |>.trans he) |>.trans (one_div _)

private theorem a_real (k r : QStar) (hr : 0 ≤ rationalValue r) :
    rationalValue (cnnaWaveA k r) =
        (1 - (rationalValue k)^2*rationalValue r) / (1 + (rationalValue k)^2*rationalValue r) := by
    have hd : 0 < 1 + (rationalValue k)^2*rationalValue r := by positivity
    unfold cnnaWaveA
    rw [rational_mul, inv_real, rational_add, rational_one, rational_neg,
        rational_mul, rational_mul, ← pow_two]
    · rw [rational_add, rational_one, rational_mul, rational_mul, ← pow_two, sub_eq_add_neg, div_eq_mul_inv]
    · rw [rational_add, rational_one, rational_mul, rational_mul, ← pow_two]
      exact ne_of_gt hd

private theorem b_real (k r : QStar) (hr : 0 ≤ rationalValue r) :
    rationalValue (cnnaWaveB k r) =
        (2*rationalValue k) / (1 + (rationalValue k)^2*rationalValue r) := by
    have hd : 0 < 1 + (rationalValue k)^2*rationalValue r := by positivity
    unfold cnnaWaveB
    rw [rational_mul, inv_real, rational_add, ← two_mul]
    · rw [rational_add, rational_one, rational_mul, rational_mul, ← pow_two, div_eq_mul_inv]
    · rw [rational_add, rational_one, rational_mul, rational_mul, ← pow_two]
      exact ne_of_gt hd

theorem cayley_rectangular (u : ℝ) :
    cayley u = ((1-u^2)/(1+u^2) : ℝ) - (((2*u)/(1+u^2) : ℝ) : ℂ)*Complex.I := by
    have hd : (1:ℂ) + axis u ≠ 0 := by
        intro h
        have e := congrArg Complex.re h
        simp [axis, Complex.mul_re] at e
    have hr : (1:ℂ) + (u:ℂ)^2 ≠ 0 := by
        have hn : (1:ℝ) + u^2 ≠ 0 := by positivity
        exact_mod_cast hn
    rw [cayley]
    push_cast
    field_simp [hd, hr]
    unfold axis
    linear_combination (((u:ℂ)^2)*2) * Complex.I_sq

noncomputable def chart (r : ℝ) (x p : QStar) : ℂ :=
    ((Real.sqrt r * rationalValue x : ℝ) : ℂ) + (rationalValue p : ℂ)*Complex.I

theorem native_mode (k r x p : QStar) (hr : 0 ≤ rationalValue r) :
    chart (rationalValue r) (cnnaWaveMode k r x p).1 (cnnaWaveMode k r x p).2 =
        cayley (rationalValue k * Real.sqrt (rationalValue r)) *
            chart (rationalValue r) x p := by
    dsimp only [chart, cnnaWaveMode]
    simp only [rational_add, rational_mul, rational_neg, a_real k r hr, b_real k r hr]
    rw [cayley_rectangular, mul_pow, Real.sq_sqrt hr]
    push_cast
    have hn : (1:ℂ) + (rationalValue k : ℂ)^2 * (rationalValue r : ℂ) ≠ 0 := by
        have hp : (1:ℝ) + (rationalValue k)^2 * rationalValue r ≠ 0 := by positivity
        exact_mod_cast hp
    have hs : ((√(rationalValue r) : ℝ) : ℂ)^2 = (rationalValue r : ℂ) := by
        exact_mod_cast Real.sq_sqrt hr
    field_simp [hn]
    linear_combination
        (2*(rationalValue k:ℂ)*((√(rationalValue r):ℝ):ℂ)*(rationalValue p:ℂ)) * Complex.I_sq +
        (2*(rationalValue k:ℂ)*(rationalValue x:ℂ)*Complex.I) * hs

noncomputable def frequency (q : TreeN) (w : Word (Child q)) : ℝ :=
    Real.sqrt (rationalValue (omegaHaarWordRate q w))

theorem frequency_nil (q : TreeN) : frequency q [] = 0 := by
    simp only [frequency, omegaHaarWordRate, rational_zero, Real.sqrt_zero]

theorem rate_nonneg (q : TreeN) (hq : 1 < count q) (w : Word (Child q)) :
    0 ≤ rationalValue (omegaHaarWordRate q w) := by
    cases w with
    | nil => rw [omegaHaarWordRate, rational_zero]
    | cons c w =>
        change 0 ≤ rationalValue (omegaHaarEnergyRate q (Word.depth w))
        rw [InverseHaar.native_rate, InverseHaar.eig]
        have h : (1:ℝ) ≤ count q := by exact_mod_cast hq.le
        exact mul_nonneg (sub_nonneg.mpr h) (by positivity)

noncomputable def coordinate (q : TreeN) (u : R186DiracCore q) (w : Word (Child q)) : ℂ :=
    match w with
    | [] => (rationalValue (u.2.fn []) : ℂ) + (rationalValue (u.1.fn []) : ℂ)*Complex.I
    | c::v => (Real.sqrt (rationalValue (omegaSectorCylinderWeight q (Word.depth (c::v)))) : ℂ) *
        chart (rationalValue (omegaHaarWordRate q (c::v))) (u.2.fn (c::v)) (u.1.fn (c::v))

theorem native_core_step (q : TreeN) (hq : 1 < count q) (k : QStar) (u : R186DiracCore q)
    (w : Word (Child q)) :
    coordinate q (p3ctCoreStep q k u) w =
        cayley (rationalValue k * frequency q w) * coordinate q u w := by
    cases w with
    | nil =>
        have h := p3ct_core_step_constant q k u
        dsimp only [coordinate]
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        rw [h1, h2, frequency_nil, mul_zero, cayley_zero, one_mul]
    | cons c w =>
        have h := p3ct_core_step_read q k u c w
        dsimp only [coordinate]
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        rw [h1, h2, native_mode k _ _ _ (rate_nonneg q hq (c::w))]
        change _ * (cayley (rationalValue k * frequency q (c::w)) * _) = _
        rw [mul_left_comm]

theorem native_core_iterate (q : TreeN) (hq : 1 < count q) (k : QStar) (n : TreeN)
    (u : R186DiracCore q) (w : Word (Child q)) :
    coordinate q (p3cuCoreIterate q k n u) w =
        (cayley (rationalValue k * frequency q w))^count n * coordinate q u w := by
    induction n with
    | nil => change _ = _^0 * _; rw [pow_zero, one_mul]; rfl
    | cons a n ih =>
        change coordinate q (p3ctCoreStep q k (p3cuCoreIterate q k n u)) w =
            _^(count n + 1) * _
        rw [native_core_step q hq, ih, pow_succ', mul_assoc]

theorem port_count (q : TreeN) : IndexPort.count q = count q := by
    induction q with
    | nil => rfl
    | cons a q ih => change IndexPort.count q + 1 = count q + 1; rw [ih]

private def deepWord (q : TreeN) (hq : 1 < count q) (n : ℕ) : Word (Child q) :=
    List.replicate (n+1) (decode ⟨0, by rw [port_count]; omega⟩)

private theorem depth_count (q : TreeN) (w : Word (Child q)) : count (Word.depth w) = w.length := by
    induction w with
    | nil => rfl
    | cons c w ih => change count (Word.depth w) + 1 = w.length + 1; rw [ih]

theorem native_sharp (q : TreeN) (hq : 1 < count q) (k : ℝ) (hk : k ≠ 0) :
    ‖defect (frequency q) k‖ = 2 := by
    apply defect_norm_eq _ _ (deepWord q hq)
    have hq' : (1:ℝ) < count q := by exact_mod_cast hq
    have hg : Tendsto (fun n : ℕ => ((count q : ℝ)-1) * (count q : ℝ)^n) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hq').const_mul_atTop (sub_pos.mpr hq')
    have hs := Real.tendsto_sqrt_atTop.comp hg
    have ht := hs.const_mul_atTop (abs_pos.mpr hk)
    refine ht.congr' (.of_forall fun n => ?_)
    change |k| * √(((count q:ℝ)-1)*(count q:ℝ)^n) = |k * frequency q (deepWord q hq n)|
    rw [abs_mul, abs_of_nonneg (show 0 ≤ frequency q (deepWord q hq n) from Real.sqrt_nonneg _)]
    congr 2
    unfold deepWord
    rw [List.replicate_succ, omegaHaarWordRate, InverseHaar.native_rate, InverseHaar.eig,
        depth_count, List.length_replicate]

end CNNA.P72
