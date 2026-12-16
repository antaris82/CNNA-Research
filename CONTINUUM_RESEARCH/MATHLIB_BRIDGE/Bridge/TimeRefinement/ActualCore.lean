import Bridge.TimeRefinement.ActualModes
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate ActualCore.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.ActualCore.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison
open TField TOField LocalStar.Energy
open Filter
open scoped ENNReal Topology BigOperators

namespace CNNA.P72

private theorem inL_mem {A : Type} (x : A) (l : List A) : ListOps.InL x l ↔ x ∈ l := by
    induction l with
    | nil => exact ⟨False.elim, fun h => (List.not_mem_nil h).elim⟩
    | cons a l ih =>
        change (x = a ∨ ListOps.InL x l) ↔ x ∈ a :: l
        rw [List.mem_cons, ih]

private theorem coordinate_zero (q : TreeN) (u : R186DiracCore q) (w : Word (Child q))
    (h1 : u.1.fn w = @CSR.zero QStar _) (h2 : u.2.fn w = @CSR.zero QStar _) :
    coordinate q u w = 0 := by
    cases w <;> simp only [coordinate, chart, h1, h2, rational_zero, mul_zero,
        Complex.ofReal_zero, zero_mul, add_zero]

noncomputable def coreVector (q : TreeN) (u : R186DiracCore q) : EnergySpace (Word (Child q)) := by
    classical
    refine ⟨coordinate q u, ?_⟩
    apply (lp.monotone (by norm_num : (0:ℝ≥0∞) ≤ 2))
    apply memℓp_zero
    apply (u.1.supp.toFinset ∪ u.2.supp.toFinset).finite_toSet.subset
    intro w hw
    by_contra hn
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset, not_or] at hn
    have h1 := u.1.vanish w (fun h => hn.1 ((inL_mem _ _).mp h))
    have h2 := u.2.vanish w (fun h => hn.2 ((inL_mem _ _).mp h))
    exact hw (coordinate_zero q u w h1 h2)

theorem coreVector_apply (q : TreeN) (u : R186DiracCore q) (w : Word (Child q)) :
    coreVector q u w = coordinate q u w := rfl

private theorem real_sumL {A : Type} [DecidableEq A] (l : List A) (hl : ListOps.NodupL l)
    (f : A → QStar) : rationalValue (LocalStar.sumL l f) = ∑ a ∈ l.toFinset, rationalValue (f a) := by
    induction l with
    | nil => simp only [LocalStar.sumL_nil, rational_zero, List.toFinset_nil, Finset.sum_empty]
    | cons a l ih =>
        change (¬ ListOps.InL a l ∧ ListOps.NodupL l) at hl
        have ha : a ∉ l.toFinset := by
            simpa only [List.mem_toFinset, ← inL_mem] using hl.1
        rw [LocalStar.sumL_cons, rational_add, ih hl.2, List.toFinset_cons, Finset.sum_insert ha]

private theorem coordinate_sq (q : TreeN) (hq : 1 < count q) (u : R186DiracCore q)
    (w : Word (Child q)) :
    ‖coordinate q u w‖^2 =
        rationalValue (HMul.hMul (omegaSectorCylinderWeight q (Word.depth w))
            (p3ctModeEnergy (omegaHaarWordRate q w) (u.2.fn w,u.1.fn w))) +
        (if w = [] then rationalValue (u.2.fn [])^2 else 0) := by
    classical
    cases w with
    | nil =>
        have hroot : rationalValue (TField.inv (omegaWordLevelCount q TreeN.zero)) = 1 := by
            change rationalValue (TField.inv (𝟙 : QStar)) = 1
            rw [TOField.inv_one, rational_one]
        simp only [coordinate, omegaHaarWordRate, p3ctModeEnergy, rational_add, rational_mul,
            rational_zero, eq_self, ite_true, Word.depth, omegaSectorCylinderWeight,
            hroot, one_mul, zero_mul, add_zero]
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
            zero_add]
        ring
    | cons c w =>
        have hq0 : TreeN.PathLT TreeN.zero q := (IndexPort.count_lt _ _).mpr (by change 0 < IndexPort.count q; rw [port_count]; omega)
        have hw : 0 ≤ rationalValue (omegaSectorCylinderWeight q (Word.depth (c::w))) :=
            ((rational_lt _ _).mp (omegaSectorCylinderWeight_pos q (TOField.natCast_pos hq0) _)).le.trans' (by rw [rational_zero])
        have hr := rate_nonneg q hq (c::w)
        simp only [coordinate, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt hw, p3ctModeEnergy, rational_add, rational_mul, List.cons_ne_nil, ite_false, add_zero]
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [chart, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
            zero_add]
        have hs := Real.sq_sqrt hr
        linear_combination
            (rationalValue (omegaSectorCylinderWeight q (Word.depth (c::w))) *
                (rationalValue (u.2.fn (c::w)))^2) * hs

theorem coreVector_energy (q : TreeN) (hq : 1 < count q) (u : R186DiracCore q) :
    ‖coreVector q u‖^2 = rationalValue (p3cuCoreAugmentedEnergy q u) := by
    classical
    let N := TreeN.maxN u.1.dep u.2.dep
    let L := (Ground.Tfull q N).verts
    have hu1 := Energy.vanishFrom_mono u.1.vanishFrom
        (succ_le_succ' (TreeN.le_maxN_left u.1.dep u.2.dep))
    have hu2 := Energy.vanishFrom_mono u.2.vanishFrom
        (succ_le_succ' (TreeN.le_maxN_right u.1.dep u.2.dep))
    have hout (w : Word (Child q)) (hw : w ∉ L.toFinset) : ‖coreVector q u w‖^2 = 0 := by
        have hn : ¬ TreeN.PathLE (Word.depth w) N := fun h =>
            hw (List.mem_toFinset.mpr ((inL_mem _ _).mp ((Ground.Tfull_mem N w).mpr h)))
        have hbig : TreeN.PathLE (TreeN.succ N) (Word.depth w) := by
            exact TreeN.succ_le_of_lt ((IndexPort.count_lt _ _).mpr (by rw [port_count, port_count]; exact Nat.lt_of_not_ge (fun hh => hn ((count_le _ _).mpr hh))))
        rw [coreVector_apply, coordinate_zero q u w (hu1 w hbig) (hu2 w hbig), norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [norm_sq_sum, tsum_eq_sum hout, p3cuCoreAugmentedEnergy, rational_add,
        p3ct_core_energy_sum q N u hu1 hu2, real_sumL _ (Ground.Tfull q N).nodup, rational_mul]
    simp only [coreVector_apply, coordinate_sq q hq, Finset.sum_add_distrib, ← pow_two]
    have hnil : ([] : Word (Child q)) ∈ L.toFinset :=
        List.mem_toFinset.mpr ((inL_mem _ _).mp ((Ground.Tfull_mem N []).mpr (TreeN.zero_le N)))
    congr 1
    rw [Finset.sum_eq_single ([] : Word (Child q))]
    · simp only [eq_self, ite_true]
    · intro w _ hw; simp only [hw, ite_false]
    · intro h; exact (h hnil).elim

theorem coreVector_sub (q : TreeN) (u v : R186DiracCore q) :
    coreVector q (p3cuCoreDifference u v) = coreVector q u - coreVector q v := by
    ext w
    change coordinate q (p3cuCoreDifference u v) w = coordinate q u w - coordinate q v w
    cases w <;> simp only [coordinate, chart, p3cuCoreDifference, Energy.FinPot.sub,
        Energy.FinPot.add, Energy.FinPot.neg, rational_add, rational_neg]
    all_goals push_cast; ring

theorem coreVector_step (q : TreeN) (hq : 1 < count q) (k : QStar) (u : R186DiracCore q) :
    coreVector q (p3ctCoreStep q k u) = step (frequency q) (rationalValue k) (coreVector q u) := by
    ext w
    exact native_core_step q hq k u w

theorem coreVector_iterate (q : TreeN) (hq : 1 < count q) (k : QStar) (n : TreeN)
    (u : R186DiracCore q) :
    coreVector q (p3cuCoreIterate q k n u) =
        (step (frequency q) (rationalValue k))^[count n] (coreVector q u) := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        change coreVector q (p3ctCoreStep q k (p3cuCoreIterate q k n u)) =
            _^[count n + 1] (coreVector q u)
        rw [coreVector_step q hq, ih, Function.iterate_succ_apply']

noncomputable def rationalGrid (t : ℚ) (j : ℕ) : QStar :=
    rationalInput (t/(2*(2:ℚ)^j))

theorem native_grid (q : TreeN) (hq : 1 < count q) (t : ℚ) (j : ℕ) (u : R186DiracCore q) :
    coreVector q (p3cuCoreIterate q (rationalGrid t j) (path (2^j)) u) =
        refined (frequency q) (t:ℝ) j (coreVector q u) := by
    rw [coreVector_iterate q hq, count_path, refined_apply_iterate, rationalGrid, rationalInput_spec]
    push_cast
    rfl

theorem native_core_strong (q : TreeN) (hq : 1 < count q) (t : ℚ) (u : R186DiracCore q) :
    Tendsto (fun j => coreVector q (p3cuCoreIterate q (rationalGrid t j) (path (2^j)) u))
        atTop (𝓝 (flow (frequency q) (t:ℝ) (coreVector q u))) := by
    simpa only [native_grid q hq] using strong_refinement (frequency q) (t:ℝ) (coreVector q u)

end CNNA.P72
