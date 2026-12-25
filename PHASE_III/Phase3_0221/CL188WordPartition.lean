import Phase3_0212.CriticalShellMoment
import Rootless_Global.G690HaarSpectralCounting

open CSR CRing TField TOField ListOps

namespace LocalStar.Rootless

open Energy

def gWordRatio (b : TreeN) (r : QStar) : QStar :=
    natCast (TreeN.succ b) * r

def gWordPartition (b : TreeN) (r : QStar) : TreeN → QStar :=
    c34Sum (fun n => r181HaarMultiplicity b n * c34Pow r n)

theorem g_word_shell (b n : TreeN) (r : QStar) :
    r181HaarMultiplicity b n * c34Pow r n = natCast b * c34Pow (gWordRatio b r) n := by
    induction n with
    | nil =>
        rw [r181HaarMultiplicity_rate, omegaHaarEnergyRate, r181Arity_difference]
        change natCast b * (𝟙 : QStar) * 𝟙 = natCast b * 𝟙
        rw [mul_one]
    | cons h n ih =>
        cases h
        change r181HaarMultiplicity b (TreeN.succ n) * (c34Pow r n * r) =
            natCast b * (c34Pow (gWordRatio b r) n * gWordRatio b r)
        rw [r181HaarMultiplicity_rate, r164HaarRate_step, ← r181HaarMultiplicity_rate,
            mul_comm (natCast (TreeN.succ b)), mul_mul_mul_comm, ih, mul_assoc]
        rfl

theorem g_word_sum (b N : TreeN) (r : QStar) :
    gWordPartition b r N = natCast b * c34Sum (c34Pow (gWordRatio b r)) N := by
    unfold gWordPartition
    rw [← c34_sum_mul_left]
    exact congrArg (fun f => c34Sum f N) (funext fun n => g_word_shell b n r)

theorem g_word_partition_remainder (b N : TreeN) (r : QStar) :
    (𝟙 + -gWordRatio b r) * gWordPartition b r N +
        natCast b * c34Pow (gWordRatio b r) N = natCast b := by
    have h := c34_geometric (gWordRatio b r) N
    rw [c34_sum_mul_left] at h
    rw [g_word_sum, mul_left_comm, ← left_distrib, h, mul_one]

private theorem g_word_positive {x : QStar} (hx : x < 𝟙) : 𝟘 < 𝟙 + -x := by
    intro h
    have e := add_le_add_right x h
    rw [zero_add, sub_add_cancel'] at e
    exact hx e

theorem g_word_partition_lower (b N : TreeN) (r : QStar) (hr : 𝟙 ≤ gWordRatio b r) :
    natCast b * natCast N ≤ gWordPartition b r N := by
    rw [g_word_sum]
    apply mul_le_mul_of_nonneg_left (natCast_nonneg b)
    induction N with
    | nil => exact le_refl (𝟘 : QStar)
    | cons h n ih =>
        change 𝟙 + natCast n ≤ c34Sum _ n + c34Pow (gWordRatio b r) n
        rw [add_comm 𝟙]
        exact add_le_add ih (c34_one_le_pow hr n)

theorem g_word_partition_upper (b N : TreeN) (r : QStar)
    (hr : 𝟘 ≤ r) (ht : gWordRatio b r < 𝟙) :
    gWordPartition b r N ≤ natCast b * inv (𝟙 + -gWordRatio b r) := by
    apply le_mul_inv_of_mul_le (g_word_positive ht)
    rw [mul_comm]
    have hn : 𝟘 ≤ gWordRatio b r := mul_nonneg (natCast_nonneg _) hr
    exact le_trans (le_add_of_nonneg_right
        (mul_nonneg (natCast_nonneg b) (c34_pow_nonneg hn N)))
        (le_of_eq (g_word_partition_remainder b N r))

private theorem g_word_arch (x : QStar) : x < natCast (TreeN.succ (archBound x)) := by
    apply lt_of_le_of_lt (le_archBound x)
    change natCast (archBound x) < 𝟙 + natCast (archBound x)
    rw [add_comm]
    exact lt_add_of_pos_right zero_lt_one

theorem g_word_partition_threshold (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (r : QStar) (hr : 𝟘 ≤ r) :
    (∃ B : QStar, ∀ N, gWordPartition b r N ≤ B) ↔ gWordRatio b r < 𝟙 := by
    constructor
    · rintro ⟨B,hB⟩ h
      let x : QStar := inv (natCast b) * B
      let N := TreeN.succ (archBound x)
      have e := le_trans (g_word_partition_lower b N r h) (hB N)
      have d := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos (natCast_pos hb))) e
      rw [← mul_assoc, inv_mul_self (ne_zero_of_pos (natCast_pos hb)), one_mul] at d
      exact g_word_arch x d
    · intro ht
      exact ⟨_, fun N => g_word_partition_upper b N r hr ht⟩

private theorem g_word_pow_charge (x : QStar) (hn : 𝟘 ≤ x) (hx : x ≤ 𝟙) (N : TreeN) :
    natCast N * c34Pow x N ≤ c34Sum (c34Pow x) N := by
    induction N with
    | nil =>
        change (𝟘 : QStar) * 𝟙 ≤ 𝟘
        rw [zero_mul]
        exact le_refl _
    | cons h n ih =>
        change (𝟙 + natCast n) * (c34Pow x n * x) ≤ c34Sum (c34Pow x) n + c34Pow x n
        have he := mul_le_mul_of_nonneg_left (c34_pow_nonneg hn n) hx
        rw [mul_one] at he
        rw [right_distrib, one_mul, add_comm]
        exact add_le_add (le_trans (mul_le_mul_of_nonneg_left (natCast_nonneg n) he) ih) he

def gWordDepth (b : TreeN) (r ε : QStar) : TreeN :=
    TreeN.succ (archBound (inv ((𝟙 + -gWordRatio b r) * ε)))

theorem g_word_tail (b : TreeN) (r ε : QStar) (hr : 𝟘 ≤ r) (ht : gWordRatio b r < 𝟙)
    (he : 𝟘 < ε) (N : TreeN) (hN : TreeN.PathLE (gWordDepth b r ε) N) :
    c34Pow (gWordRatio b r) N < ε := by
    let x := gWordRatio b r
    have hn : 𝟘 ≤ x := mul_nonneg (natCast_nonneg _) hr
    have hd := g_word_positive ht
    have hpos := mul_pos hd he
    have hbound := lt_of_lt_of_le (g_word_arch (inv ((𝟙 + -x) * ε))) (natCast_le hN)
    intro h
    have hch := le_trans (mul_le_mul_of_nonneg_left (natCast_nonneg N) h)
        (g_word_pow_charge x hn (le_of_lt ht) N)
    have hgeom := c34_geometric x N
    rw [c34_sum_mul_left] at hgeom
    have hu := le_trans (mul_le_mul_of_nonneg_left (le_of_lt hd) hch)
        (le_trans (le_add_of_nonneg_right (c34_pow_nonneg hn N)) (le_of_eq hgeom))
    rw [mul_left_comm] at hu
    have heq := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hpos)) hu
    rw [mul_assoc, TField.mul_inv_cancel' (ne_zero_of_pos hpos), mul_one, one_mul] at heq
    exact hbound heq

def gWordUnit (b : TreeN) (r : QStar) : QStar :=
    inv (natCast b) * (𝟙 + -gWordRatio b r)

theorem g_word_normalized_remainder (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (r : QStar) (N : TreeN) :
    gWordUnit b r * gWordPartition b r N + c34Pow (gWordRatio b r) N = 𝟙 := by
    have h := congrArg (fun y => inv (natCast b) * y) (g_word_partition_remainder b N r)
    rw [left_distrib, ← mul_assoc, ← mul_assoc, inv_mul_self (ne_zero_of_pos (natCast_pos hb)),
        one_mul] at h
    exact h

def GWordNormalized (b : TreeN) (r a : QStar) : Prop :=
    𝟘 < a ∧ (∀ N, a * gWordPartition b r N ≤ 𝟙) ∧
        ∀ C, (∀ N, a * gWordPartition b r N ≤ C) → 𝟙 ≤ C

theorem g_word_normalized (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (r : QStar) (hr : 𝟘 ≤ r) (ht : gWordRatio b r < 𝟙) :
    GWordNormalized b r (gWordUnit b r) := by
    have hn : 𝟘 ≤ gWordRatio b r := mul_nonneg (natCast_nonneg _) hr
    refine ⟨mul_pos (inv_pos (natCast_pos hb)) (g_word_positive ht), ?_, ?_⟩
    · intro N
      exact le_trans (le_add_of_nonneg_right (c34_pow_nonneg hn N))
          (le_of_eq (g_word_normalized_remainder b hb r N))
    · intro C hC
      apply le_of_not_lt
      intro h
      let N := gWordDepth b r (𝟙 + -C)
      have ht' := g_word_tail b r _ hr ht (g_word_positive h) N (TreeN.le_refl N)
      have e := add_lt_add_of_le_of_lt (hC N) ht'
      rw [g_word_normalized_remainder b hb, add_left_comm, add_neg_cancel, add_zero] at e
      exact lt_irrefl _ e

private theorem g_word_normalized_le (b : TreeN) (r a d : QStar)
    (ha : GWordNormalized b r a) (hd : GWordNormalized b r d) : a ≤ d := by
    have hx : 𝟙 ≤ inv a * d := by
        apply hd.2.2
        intro N
        have h := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos ha.1)) (ha.2.1 N)
        rw [← mul_assoc, inv_mul_self (ne_zero_of_pos ha.1), one_mul, mul_one] at h
        rw [mul_comm (inv a) d]
        exact mul_le_mul_of_nonneg_left (le_of_lt hd.1) h
    have h := mul_le_mul_of_nonneg_left (le_of_lt ha.1) hx
    rwa [mul_one, ← mul_assoc, TField.mul_inv_cancel' (ne_zero_of_pos ha.1), one_mul] at h

theorem g_word_normalized_iff (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (r a : QStar) (hr : 𝟘 ≤ r) :
    GWordNormalized b r a ↔ gWordRatio b r < 𝟙 ∧ a = gWordUnit b r := by
    constructor
    · intro ha
      have ht : gWordRatio b r < 𝟙 := by
          apply (g_word_partition_threshold b hb r hr).mp
          refine ⟨inv a, ?_⟩
          intro N
          have h := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos ha.1)) (ha.2.1 N)
          rwa [← mul_assoc, inv_mul_self (ne_zero_of_pos ha.1), one_mul, mul_one] at h
      have hd := g_word_normalized b hb r hr ht
      exact ⟨ht, le_antisymm (g_word_normalized_le b r _ _ ha hd)
          (g_word_normalized_le b r _ _ hd ha)⟩
    · rintro ⟨ht,rfl⟩
      exact g_word_normalized b hb r hr ht

theorem g_word_first_mass (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (r a : QStar) (hr : 𝟘 ≤ r) (ha : GWordNormalized b r a) :
    a * gWordPartition b r TreeN.one + gWordRatio b r = 𝟙 := by
    rw [((g_word_normalized_iff b hb r a hr).mp ha).2]
    have h := g_word_normalized_remainder b hb r TreeN.one
    change _ + 𝟙 * gWordRatio b r = _ at h
    rwa [one_mul] at h

theorem g_word_ratio_identified (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (r s a d : QStar) (hr : 𝟘 ≤ r) (hs : 𝟘 ≤ s)
    (ha : GWordNormalized b r a) (hd : GWordNormalized b s d)
    (h : a * gWordPartition b r TreeN.one = d * gWordPartition b s TreeN.one) : r = s := by
    have e := g_word_first_mass b hb r a hr ha
    rw [h, ← g_word_first_mass b hb s d hs hd] at e
    apply TField.mul_left_cancel' (a := natCast (TreeN.succ b)) (natCast_succ_ne_zero b)
    exact le_antisymm (le_of_add_le_add_left (le_of_eq e))
        (le_of_add_le_add_left (le_of_eq e.symm))

theorem g_word_cylinder_threshold (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (k : TreeN) :
    (∃ a, GWordNormalized b (omegaSectorCylinderWeight (TreeN.succ b) (TreeN.succ k)) a) ↔
        TreeN.PathLT TreeN.zero k := by
    let q := TreeN.succ b
    have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ b)
    have hq' : (𝟙 : QStar) < natCast q := by
        change 𝟙 < 𝟙 + natCast b
        exact lt_add_of_pos_right (natCast_pos hb)
    have hr := omegaSectorCylinderWeight_nonneg q hq (TreeN.succ k)
    have hstep : gWordRatio b (omegaSectorCylinderWeight q (TreeN.succ k)) =
        omegaSectorCylinderWeight q k := omegaSectorCylinderWeight_step q hq k
    constructor
    · rintro ⟨a,ha⟩
      have h := ((g_word_normalized_iff b hb _ a hr).mp ha).1
      rw [hstep] at h
      cases k with
      | nil =>
          rw [c34_weight_zero] at h
          exact False.elim (lt_irrefl _ h)
      | cons u k =>
          cases u
          exact TreeN.zero_lt_succ k
    · intro hk
      refine ⟨_, g_word_normalized b hb _ hr ?_⟩
      rw [hstep]
      cases k with
      | nil => cases hk
      | cons u k =>
          cases u
          exact c34_weight_succ_lt_one q hq' k

theorem g_word_two_step (b : TreeN) (hb : TreeN.PathLT TreeN.zero b) (N : TreeN) :
    let q := TreeN.succ b
    let r := omegaSectorCylinderWeight q (TreeN.succ TreeN.one)
    GWordNormalized b r (inv (natCast q)) ∧
        inv (natCast q) * gWordPartition b r N + omegaSectorCylinderWeight q N = 𝟙 := by
    intro q r
    have hp : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ b)
    have hn := ne_zero_of_pos hp
    have hs : gWordRatio b r = inv (natCast q) := by
        rw [show gWordRatio b r = omegaSectorCylinderWeight q TreeN.one from
          omegaSectorCylinderWeight_step q hp TreeN.one]
        change inv (natCast q * (𝟙 : QStar)) = _
        rw [mul_one]
    have hd : gWordUnit b r = inv (natCast q) := by
        apply TField.mul_left_cancel' (a := natCast b) (ne_zero_of_pos (natCast_pos hb))
        rw [gWordUnit, hs, ← mul_assoc, TField.mul_inv_cancel' (ne_zero_of_pos (natCast_pos hb)), one_mul]
        rw [← r181Arity_difference b, sub_mul, one_mul, TField.mul_inv_cancel' hn]
    obtain ⟨a, ha⟩ := (g_word_cylinder_threshold b hb TreeN.one).mpr (TreeN.zero_lt_succ [])
    have hr : 𝟘 ≤ r := omegaSectorCylinderWeight_nonneg q hp _
    have ht := ((g_word_normalized_iff b hb _ a hr).mp ha).1
    have hpow : c34Pow (gWordRatio b r) N = omegaSectorCylinderWeight q N := by
        rw [hs]
        induction N with
        | nil => exact (c34_weight_zero q).symm
        | cons h n ih =>
            cases h
            apply TField.mul_left_cancel' hn
            change natCast q * (c34Pow (inv (natCast q)) n * inv (natCast q)) =
                natCast q * omegaSectorCylinderWeight q (TreeN.succ n)
            rw [mul_left_comm, TField.mul_inv_cancel' hn, mul_one, ih, omegaSectorCylinderWeight_step q hp]
    rw [← hd, ← hpow]
    exact ⟨g_word_normalized b hb r hr ht, g_word_normalized_remainder b hb r N⟩

theorem g_word_zero_ratio (b N : TreeN) :
    gWordPartition b 𝟘 (TreeN.succ N) = natCast b := by
    have h := g_word_partition_remainder b (TreeN.succ N) 𝟘
    have hz : gWordRatio b (𝟘 : QStar) = 𝟘 := mul_zero _
    rw [hz] at h
    change (𝟙 + -(𝟘 : QStar)) * gWordPartition b 𝟘 (TreeN.succ N) +
        natCast b * (c34Pow 𝟘 N * 𝟘) = natCast b at h
    rw [neg_zero, add_zero, one_mul, mul_zero, mul_zero, add_zero] at h
    exact h

theorem g_word_zero_normalized (b : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    GWordNormalized b 𝟘 (inv (natCast b)) := by
    apply (g_word_normalized_iff b hb 𝟘 _ (le_refl _)).2
    have hz : gWordRatio b (𝟘 : QStar) = 𝟘 := mul_zero _
    refine ⟨?_, ?_⟩
    · rw [hz]
      exact zero_lt_one
    · rw [gWordUnit, hz, neg_zero, add_zero, mul_one]

theorem g_word_critical_exact (b N : TreeN) (r : QStar)
    (h : gWordRatio b r = 𝟙) :
    gWordPartition b r N = natCast b * natCast N := by
    have hp : ∀ k : TreeN, c34Pow (gWordRatio b r) k = 𝟙 := by
        intro k
        induction k with
        | nil => rfl
        | cons d k ih =>
            change c34Pow (gWordRatio b r) k * gWordRatio b r = 𝟙
            rw [ih, h, one_mul]
    have hs : ∀ k : TreeN, c34Sum (c34Pow (gWordRatio b r)) k = natCast k := by
        intro k
        induction k with
        | nil => rfl
        | cons d k ih =>
            cases d
            change c34Sum (c34Pow (gWordRatio b r)) k +
                c34Pow (gWordRatio b r) k = 𝟙 + natCast k
            rw [ih, hp, add_comm]
    rw [g_word_sum, hs]

theorem g_word_critical_no_bound (b : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (r : QStar) (hr : 𝟘 ≤ r) (h : gWordRatio b r = 𝟙) :
    ¬ (∃ B : QStar, ∀ N, gWordPartition b r N ≤ B) := by
    intro hB
    have ht := (g_word_partition_threshold b hb r hr).mp hB
    rw [h] at ht
    exact lt_irrefl _ ht

end LocalStar.Rootless
