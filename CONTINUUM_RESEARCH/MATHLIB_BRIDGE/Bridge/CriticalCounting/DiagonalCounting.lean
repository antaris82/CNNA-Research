import Rootless_Global.G698HaarCriticalCounting
import Bridge.NumberEvaluation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Normed
-- CL-29 (claim 4d77472615674a8f8eaaf5318248e589): accepted candidate DiagonalCounting.lean, body verbatim; integrated as comparison module Bridge.CriticalCounting.DiagonalCounting.
-- No import line was renamed (single-file candidate); all other lines are unchanged.

open Filter Topology
open scoped BigOperators

namespace CNNAComparison.CL29

open CSR CRing LocalStar LocalStar.Rootless

noncomputable section

def arity (b : TreeN) : ℝ := (count b : ℝ) + 1

private theorem eval_nat (n : TreeN) :
    rationalValue (TField.natCast (K := QStar) n) = (count n : ℝ) := by
    induction n with
    | nil =>
        change rationalValue (CSR.zero : QStar) = ((0 : ℕ) : ℝ)
        rw [rational_zero,Nat.cast_zero]
    | cons c n ih =>
        cases c
        change rationalValue ((CSR.one : QStar) + TField.natCast n) =
            ((count n+1 : ℕ) : ℝ)
        rw [rational_add,rational_one,ih,Nat.cast_add,Nat.cast_one,_root_.add_comm]

private theorem eval_words (b : TreeN) (n : ℕ) :
    rationalValue (omegaWordLevelCount (TreeN.succ b) (path n)) = arity b ^ n := by
    induction n with
    | zero => exact rational_one
    | succ n ih =>
        change rationalValue (TField.natCast (TreeN.succ b) *
            omegaWordLevelCount (TreeN.succ b) (path n)) = arity b ^ (n+1)
        rw [rational_mul,eval_nat,ih,pow_succ]
        have h : ((count (TreeN.succ b) : ℕ) : ℝ) = arity b := by
            change ((count b + 1 : ℕ) : ℝ) = (count b : ℝ) + 1
            rw [Nat.cast_add,Nat.cast_one]
        rw [h,_root_.mul_comm]

def rate (b : TreeN) (n : ℕ) : ℝ := rationalValue (omegaHaarEnergyRate (TreeN.succ b) (path n))

theorem rate_formula (b : TreeN) (n : ℕ) :
    rate b n = (arity b - 1) * arity b ^ n := by
    unfold rate omegaHaarEnergyRate
    rw [rational_mul,r181Arity_difference,eval_nat,eval_words]
    unfold arity
    ring

private theorem arity_ge_two (b : TreeN) (hb : 1 ≤ count b) : 2 ≤ arity b := by
    have h : (1:ℝ) ≤ (count b : ℝ) := by exact_mod_cast hb
    unfold arity
    linarith

private theorem rate_strictMono (b : TreeN) (hb : 1 ≤ count b) : StrictMono (rate b) := by
    have hq := arity_ge_two b hb
    intro m n h
    rw [rate_formula,rate_formula]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith) h) (by linarith)

private theorem powers_to_top (b : TreeN) (hb : 1 ≤ count b) :
    Tendsto (fun n : ℕ => arity b ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (lt_of_lt_of_le (by norm_num) (arity_ge_two b hb))

private theorem rate_to_top (b : TreeN) (hb : 1 ≤ count b) : Tendsto (rate b) atTop atTop := by
    have hq := arity_ge_two b hb
    exact (tendsto_atTop_mono (fun n => by
        rw [rate_formula]
        exact le_mul_of_one_le_left (by positivity) (by linarith)) (powers_to_top b hb))

private theorem has_excluded (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) :
    ∃ n, x < rate b n :=
    ((rate_to_top b hb).eventually_gt_atTop x).exists

def cutoff (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) : ℕ :=
    Nat.find (has_excluded b hb x)

theorem included_iff (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) (n : ℕ) :
    rate b n ≤ x ↔ n < cutoff b hb x := by
    constructor
    · intro h
      by_contra! hle
      exact (not_lt_of_ge h) ((Nat.find_spec (has_excluded b hb x)).trans_le
          ((rate_strictMono b hb).monotone hle))
    · intro h
      exact le_of_not_gt (Nat.find_min (has_excluded b hb x) h)

def counting (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) : ℝ :=
    (if 0 ≤ x then 1 else 0) +
        rationalValue (r181HaarCumulativeCount b (path (cutoff b hb x)))

private theorem cumulative_sum (b : TreeN) (m : ℕ) :
    rationalValue (r181HaarCumulativeCount b (path m)) = ∑ n ∈ Finset.range m, rate b n := by
    induction m with
    | zero =>
        change rationalValue (CSR.zero : QStar) = _
        rw [rational_zero,Finset.range_zero,Finset.sum_empty]
    | succ m ih =>
        change rationalValue (r181HaarCumulativeCount b (path m) +
            r181HaarMultiplicity b (path m)) = _
        rw [Finset.sum_range_succ,rational_add,ih,r181HaarMultiplicity_rate]
        rfl

theorem counting_multiplicities (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) :
    counting b hb x = (if 0 ≤ x then 1 else 0) +
        ∑ n ∈ Finset.range (cutoff b hb x), rate b n := by
    rw [counting,cumulative_sum]

theorem counting_interval (b : TreeN) (hb : 1 ≤ count b) (n : ℕ) (x : ℝ)
    (hl : rate b n ≤ x) (hu : x < rate b (n+1)) :
    counting b hb x = arity b ^ (n+1) := by
    have hf : cutoff b hb x = n+1 := by
        apply le_antisymm (Nat.find_min' (has_excluded b hb x) hu)
        exact (included_iff b hb x n).mp hl
    have hx : 0 ≤ x := le_trans (by
        rw [rate_formula]
        have hq := arity_ge_two b hb
        exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) hl
    rw [counting,ite_eq_left hx,hf,← rational_one,← rational_add]
    change rationalValue (r182CountingTotal b (path n)) = _
    rw [r182CountingTotal_closed]
    exact eval_words b (n+1)

theorem integer_multiplicity (b : TreeN) (n : ℕ) :
    rate b n = ((count b * (count b + 1) ^ n : ℕ) : ℝ) := by
    rw [rate_formula,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    unfold arity
    ring

theorem counting_card_included_modes (b : TreeN) (hb : 1 ≤ count b) (x : ℝ)
    (hx : 0 ≤ x) :
    counting b hb x = (Fintype.card (Option (Σ n : Fin (cutoff b hb x),
        Fin (count b * (count b + 1) ^ n.val))) : ℝ) := by
    rw [counting_multiplicities,ite_eq_left hx,Fintype.card_option,Fintype.card_sigma,Nat.cast_succ]
    rw [_root_.add_comm]
    congr 1
    rw [Nat.cast_sum]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ((count b * (count b + 1) ^ n : ℕ) : ℝ))]
    exact Finset.sum_congr rfl (fun n _ => integer_multiplicity b n)


private theorem chamber (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) (hx : rate b 0 ≤ x) :
    ∃ n, rate b n ≤ x ∧ x < rate b (n+1) := by
    have h := (included_iff b hb x 0).mp hx
    cases he : cutoff b hb x with
    | zero => omega
    | succ n =>
        refine ⟨n,(included_iff b hb x n).mpr (by omega),?_⟩
        exact he ▸ Nat.find_spec (has_excluded b hb x)

def ratio (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) : ℝ := counting b hb x / x

theorem ratio_bounds (b : TreeN) (hb : 1 ≤ count b) (x : ℝ) (hx : rate b 0 ≤ x) :
    1/(arity b - 1) < ratio b hb x ∧ ratio b hb x ≤ arity b/(arity b-1) := by
    have hq := arity_ge_two b hb
    have hqp : 0 < arity b - 1 := by linarith
    have hxpos : 0 < x := by
        rw [rate_formula,pow_zero,_root_.mul_one] at hx
        linarith
    obtain ⟨n,hl,hu⟩ := chamber b hb x hx
    rw [ratio,counting_interval b hb n x hl hu]
    constructor
    · apply (div_lt_div_iff₀ hqp hxpos).mpr
      rw [_root_.one_mul,_root_.mul_comm]
      rw [rate_formula] at hu
      exact hu
    · apply (div_le_div_iff₀ hxpos hqp).mpr
      rw [rate_formula] at hl
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ arity b by linarith)]

theorem ratio_scale_invariant (b : TreeN) (hb : 1 ≤ count b) (x : ℝ)
    (hx : rate b 0 ≤ x) :
    ratio b hb (arity b * x) = ratio b hb x := by
    have hq : 0 < arity b := by linarith [arity_ge_two b hb]
    have hstep (n : ℕ) : rate b (n+1) = arity b * rate b n := by
        rw [rate_formula,rate_formula,pow_succ]
        ring
    obtain ⟨n,hl,hu⟩ := chamber b hb x hx
    have hl' : rate b (n+1) ≤ arity b * x := by
        rw [hstep]
        exact mul_le_mul_of_nonneg_left hl hq.le
    have hu' : arity b * x < rate b (n+1+1) := by
        rw [hstep]
        exact mul_lt_mul_of_pos_left hu hq
    unfold ratio
    rw [counting_interval b hb _ _ hl' hu', counting_interval b hb _ _ hl hu,pow_succ]
    have hx' : x ≠ 0 := by
        rw [rate_formula,pow_zero,_root_.mul_one] at hx
        have := arity_ge_two b hb
        linarith
    field_simp [hq.ne',hx']

private def rightSample (b : TreeN) (n : ℕ) : ℝ := rate b (n+1) - 1/2

private theorem right_in_chamber (b : TreeN) (hb : 1 ≤ count b) (n : ℕ) :
    rate b n ≤ rightSample b n ∧ rightSample b n < rate b (n+1) := by
    have hq := arity_ge_two b hb
    have hp : 1 ≤ arity b ^ n := one_le_pow₀ (by linarith)
    have hpp : 1 ≤ (arity b - 1) * arity b ^ n := by
        exact one_le_mul_of_one_le_of_one_le (by linarith) hp
    constructor
    · unfold rightSample
      rw [rate_formula,rate_formula,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ arity b by exact hq)
        (show 0 ≤ (arity b - 1) * arity b ^ n by linarith),hpp]
    · unfold rightSample
      linarith

private theorem rate_shift_to_top (b : TreeN) (hb : 1 ≤ count b) :
    Tendsto (fun n => rate b (n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => (rate_strictMono b hb).monotone (Nat.le_succ n)) (rate_to_top b hb)

private theorem right_to_top (b : TreeN) (hb : 1 ≤ count b) :
    Tendsto (rightSample b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro z
    filter_upwards [(rate_shift_to_top b hb).eventually_ge_atTop (z+1/2)] with n hn
    exact le_sub_iff_add_le.mpr hn

theorem left_ratio (b : TreeN) (hb : 1 ≤ count b) (n : ℕ) :
    ratio b hb (rate b n) = arity b / (arity b - 1) := by
    have hq := arity_ge_two b hb
    have hpow : 0 < arity b ^ n := by positivity
    rw [ratio,counting_interval b hb n _ le_rfl ((rate_strictMono b hb) (Nat.lt_succ_self n)),
        rate_formula,pow_succ]
    field_simp [ne_of_gt hpow, show arity b - 1 ≠ 0 by linarith]

private theorem right_ratio_tendsto (b : TreeN) (hb : 1 ≤ count b) :
    Tendsto (ratio b hb ∘ rightSample b) atTop (𝓝 (1/(arity b-1))) := by
    have hq := arity_ge_two b hb
    have hp : Tendsto (fun n : ℕ => arity b ^ (n+1)) atTop atTop :=
        tendsto_atTop_mono (fun n => pow_le_pow_right₀ (by linarith) (Nat.le_succ n))
            (powers_to_top b hb)
    have hi : Tendsto (fun n : ℕ => (arity b ^ (n+1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hp
    have hden : Tendsto (fun n : ℕ => arity b - 1 - (1/2) * (arity b ^ (n+1))⁻¹)
        atTop (𝓝 (arity b - 1)) := by
        have hc : Tendsto (fun _ : ℕ => arity b - 1) atTop (𝓝 (arity b - 1)) := tendsto_const_nhds
        simpa only [MulZeroClass.mul_zero,sub_zero] using hc.sub (hi.const_mul (1/2))
    have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst.div hden (show arity b - 1 ≠ 0 by linarith)
    refine h.congr (fun n => ?_)
    obtain ⟨hl,hu⟩ := right_in_chamber b hb n
    change 1 / (arity b - 1 - 1/2 * (arity b ^ (n+1))⁻¹) =
        counting b hb (rightSample b n) / rightSample b n
    rw [counting_interval b hb n _ hl hu]
    unfold rightSample
    rw [rate_formula]
    have hn : 0 < arity b ^ (n+1) := by positivity
    have hx : 0 < (arity b-1)*arity b ^ (n+1)-1/2 := by
        have hpre : 0 < rate b n := by
            rw [rate_formula]
            exact mul_pos (by linarith) (pow_pos (by linarith) _)
        unfold rightSample at hl
        rw [rate_formula b (n+1)] at hl
        exact hpre.trans_le hl
    have hden0 : arity b-1-1/2*(arity b ^ (n+1))⁻¹ ≠ 0 := by
        intro he
        have hm := congrArg (fun t : ℝ => t * arity b ^ (n+1)) he
        field_simp [ne_of_gt hn] at hm
        nlinarith only [hm,hx]
    field_simp [ne_of_gt hn,ne_of_gt hx,hden0]

theorem ratio_liminf (b : TreeN) (hb : 1 ≤ count b) :
    liminf (ratio b hb) atTop = 1/(arity b-1) := by
    have h := (eventually_ge_atTop (rate b 0)).mono fun x hx => (ratio_bounds b hb x hx).1.le
    have hbnd : (atTop : Filter ℝ).IsBoundedUnder (· ≥ ·) (ratio b hb) := ⟨_,h⟩
    have hub : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (ratio b hb) :=
        ⟨_,(eventually_ge_atTop (rate b 0)).mono fun x hx => (ratio_bounds b hb x hx).2⟩
    exact le_antisymm
        ((right_ratio_tendsto b hb).mapClusterPt.of_comp (right_to_top b hb) |>.liminf_le hbnd)
        (le_liminf_of_le hub.isCoboundedUnder_flip h)

theorem ratio_limsup (b : TreeN) (hb : 1 ≤ count b) :
    limsup (ratio b hb) atTop = arity b/(arity b-1) := by
    have h := (eventually_ge_atTop (rate b 0)).mono fun x hx => (ratio_bounds b hb x hx).2
    have hbnd : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (ratio b hb) := ⟨_,h⟩
    have hlb : (atTop : Filter ℝ).IsBoundedUnder (· ≥ ·) (ratio b hb) :=
        ⟨_,(eventually_ge_atTop (rate b 0)).mono fun x hx => (ratio_bounds b hb x hx).1.le⟩
    have hl : Tendsto (ratio b hb ∘ rate b) atTop (𝓝 (arity b/(arity b-1))) :=
        tendsto_const_nhds.congr (fun n => (left_ratio b hb n).symm)
    exact le_antisymm
        (limsup_le_of_le hlb.isCoboundedUnder_flip h)
        ((hl.mapClusterPt.of_comp (rate_to_top b hb)).le_limsup hbnd)

theorem no_weyl_coefficient (b : TreeN) (hb : 1 ≤ count b) (c : ℝ) :
    ¬ Tendsto (ratio b hb) atTop (𝓝 c) := by
    intro h
    have hi := (ratio_liminf b hb).symm.trans h.liminf_eq
    have hs := (ratio_limsup b hb).symm.trans h.limsup_eq
    have hq := arity_ge_two b hb
    have he := hi.trans hs.symm
    field_simp [show arity b - 1 ≠ 0 by linarith] at he
    linarith

end

end CNNAComparison.CL29
#print axioms CNNAComparison.CL29.rate_formula
#print axioms CNNAComparison.CL29.included_iff
#print axioms CNNAComparison.CL29.counting_multiplicities
#print axioms CNNAComparison.CL29.counting_interval
#print axioms CNNAComparison.CL29.integer_multiplicity
#print axioms CNNAComparison.CL29.counting_card_included_modes
#print axioms CNNAComparison.CL29.ratio_bounds
#print axioms CNNAComparison.CL29.ratio_scale_invariant
#print axioms CNNAComparison.CL29.left_ratio
#print axioms CNNAComparison.CL29.ratio_liminf
#print axioms CNNAComparison.CL29.ratio_limsup
#print axioms CNNAComparison.CL29.no_weyl_coefficient
