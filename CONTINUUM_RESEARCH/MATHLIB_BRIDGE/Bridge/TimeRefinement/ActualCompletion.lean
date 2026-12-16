import Bridge.TimeRefinement.ActualCore
-- CL-64 (claim 2c026d541cf14341913ade1eb01aa002): accepted candidate ActualCompletion.lean, body verbatim; integrated as comparison module Bridge.TimeRefinement.ActualCompletion.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless LocalStar.Energy CNNAComparison
open Filter
open scoped ENNReal Topology

namespace CNNA.P72

section
variable (q : TreeN) (hqN : 1 < count q)
variable (hq : (𝟘 : QStar) < TField.natCast q)
variable (hp : (𝟘 : QStar) ≤ TField.natCast q + -𝟙)
variable (hq1 : (𝟙 : QStar) ≤ TField.natCast q)
variable (hb1 : (𝟙 : QStar) ≤ TField.natCast q + -𝟙)

local notation "W" => omegaHaarWeightedForm q hq
local notation "F" => omegaHaarFormNorm q hq hp

include hqN in
private theorem close_bound (u v : R186DiracCore q) (j : TreeN)
    (h1 : (W).sq (u.1.sub v.1) ≤ TOField.eps j * TOField.eps j)
    (h2 : (F).sq (u.2.sub v.2) ≤ TOField.eps j * TOField.eps j) :
    dist (coreVector q u) (coreVector q v) ≤ 2 * rationalValue (TOField.eps j) := by
    have h := (rational_le _ _).mp
        (p3cv_core_product_energy_lower q hq hp (p3cuCoreDifference u v))
    rw [← coreVector_energy q hqN, coreVector_sub] at h
    change ‖coreVector q u - coreVector q v‖^2 ≤
        rationalValue ((W).sq (u.1.sub v.1) + (F).sq (u.2.sub v.2)) at h
    rw [rational_add] at h
    have ha := (rational_le _ _).mp h1
    have hb := (rational_le _ _).mp h2
    rw [rational_mul] at ha hb
    rw [dist_eq_norm]
    have he := positive_precision j
    nlinarith [norm_nonneg (coreVector q u - coreVector q v)]

private noncomputable def samples (X : MC W) (Y : MC F) (n : ℕ) :
    EnergySpace (Word (Child q)) := coreVector q (X.seq (path n),Y.seq (path n))

include hqN in
private theorem samples_cauchy (X : MC W) (Y : MC F) :
    CauchySeq (samples q hq hp X Y) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨j,hj⟩ := precision_cofinal (ε/2) (by positivity)
    refine ⟨max (count (X.mod j)) (count (Y.mod j)), fun m hm n hn => ?_⟩
    have hmX : TreeN.PathLE (X.mod j) (path m) :=
        (count_le _ _).mpr (by rw [count_path]; exact (le_max_left _ _).trans hm)
    have hmY : TreeN.PathLE (Y.mod j) (path m) :=
        (count_le _ _).mpr (by rw [count_path]; exact (le_max_right _ _).trans hm)
    have hnX : TreeN.PathLE (X.mod j) (path n) :=
        (count_le _ _).mpr (by rw [count_path]; exact (le_max_left _ _).trans hn)
    have hnY : TreeN.PathLE (Y.mod j) (path n) :=
        (count_le _ _).mpr (by rw [count_path]; exact (le_max_right _ _).trans hn)
    have h := close_bound q hqN hq hp (X.seq (path m),Y.seq (path m)) (X.seq (path n),Y.seq (path n)) j
        (X.cauchy _ _ _ hmX hnX) (Y.cauchy _ _ _ hmY hnY)
    exact h.trans_lt (by linarith)

private noncomputable def image (X : MC W) (Y : MC F) : EnergySpace (Word (Child q)) :=
    (cauchySeq_tendsto_of_complete (samples_cauchy q hqN hq hp X Y)).choose

private theorem image_spec (X : MC W) (Y : MC F) :
    Tendsto (samples q hq hp X Y) atTop (𝓝 (image q hqN hq hp X Y)) :=
    (cauchySeq_tendsto_of_complete (samples_cauchy q hqN hq hp X Y)).choose_spec

private theorem image_equiv (X X' : MC W) (Y Y' : MC F) (hx : MRel W X X') (hy : MRel F Y Y') :
    image q hqN hq hp X Y = image q hqN hq hp X' Y' := by
    have h := (image_spec q hqN hq hp X Y).sub (image_spec q hqN hq hp X' Y')
    suffices hz : Tendsto (fun n => samples q hq hp X Y n - samples q hq hp X' Y' n) atTop (𝓝 0) by
        exact sub_eq_zero.mp (tendsto_nhds_unique h hz)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨j,hj⟩ := precision_cofinal (ε/2) (by positivity)
    obtain ⟨A,hA⟩ := hx j
    obtain ⟨B,hB⟩ := hy j
    refine ⟨max (count A) (count B), fun n hn => ?_⟩
    have hnA : TreeN.PathLE A (path n) :=
        (count_le _ _).mpr (by rw [count_path]; exact (le_max_left _ _).trans hn)
    have hnB : TreeN.PathLE B (path n) :=
        (count_le _ _).mpr (by rw [count_path]; exact (le_max_right _ _).trans hn)
    have hd := close_bound q hqN hq hp (X.seq (path n),Y.seq (path n))
        (X'.seq (path n),Y'.seq (path n)) j (hA _ hnA) (hB _ hnB)
    rw [dist_eq_norm] at hd
    rw [dist_zero_right]
    exact hd.trans_lt (by linarith)

noncomputable def completedVector : Comp W → Comp F → EnergySpace (Word (Child q)) :=
    Quotient.lift₂ (image q hqN hq hp) (fun _ _ _ _ hx hy => image_equiv q hqN hq hp _ _ _ _ hx hy)

theorem completed_intertwine (k : QStar) (n : TreeN) (X : Comp W) (Y : Comp F) :
    let V := p3cwCoreCompletedIterate q hq hp hq1 hb1 k n X Y
    completedVector q hqN hq hp V.1 V.2 =
        (step (frequency q) (rationalValue k))^[count n] (completedVector q hqN hq hp X Y) := by
    refine Quotient.inductionOn₂ X Y ?_
    intro x y
    change completedVector q hqN hq hp (p3cwCoreCompletedIterate q hq hp hq1 hb1 k n (cls x) (cls y)).1
        (p3cwCoreCompletedIterate q hq hp hq1 hb1 k n (cls x) (cls y)).2 =
        (step (frequency q) (rationalValue k))^[count n] (completedVector q hqN hq hp (cls x) (cls y))
    rw [p3cw_core_completed_read]
    change image q hqN hq hp (p3cwCoreMC q hq hp hq1 hb1 k n x y).1
        (p3cwCoreMC q hq hp hq1 hb1 k n x y).2 = _
    let M := (step (frequency q) (rationalValue k))^[count n]
    have hM : Continuous M := (step (frequency q) (rationalValue k)).continuous.iterate _
    have hs := (hM.continuousAt.tendsto.comp (image_spec q hqN hq hp x y))
    apply tendsto_nhds_unique (image_spec q hqN hq hp _ _)
    refine hs.congr' (.of_forall fun j => ?_)
    exact (coreVector_iterate q hqN k n (x.seq (path j),y.seq (path j))).symm

theorem completed_dyadic (t : ℚ) (j : ℕ) (X : Comp W) (Y : Comp F) :
    let V := p3cwCoreCompletedIterate q hq hp hq1 hb1 (rationalGrid t j) (path (2^j)) X Y
    completedVector q hqN hq hp V.1 V.2 =
        refined (frequency q) (t:ℝ) j (completedVector q hqN hq hp X Y) := by
    dsimp only
    rw [completed_intertwine q hqN hq hp hq1 hb1, count_path, refined_apply_iterate,
        rationalGrid, rationalInput_spec]
    push_cast
    rfl

theorem completed_strong (t : ℚ) (X : Comp W) (Y : Comp F) :
    Tendsto (fun j =>
        let V := p3cwCoreCompletedIterate q hq hp hq1 hb1 (rationalGrid t j) (path (2^j)) X Y
        completedVector q hqN hq hp V.1 V.2) atTop
        (𝓝 (flow (frequency q) (t:ℝ) (completedVector q hqN hq hp X Y))) := by
    convert strong_refinement (frequency q) (t:ℝ) (completedVector q hqN hq hp X Y) using 1
    exact funext fun j => completed_dyadic q hqN hq hp hq1 hb1 t j X Y

end
end CNNA.P72
