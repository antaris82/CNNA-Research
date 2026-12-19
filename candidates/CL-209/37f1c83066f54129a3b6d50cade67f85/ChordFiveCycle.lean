import ChordCadenceDrift
import ChordPartitionMemory
import Phase3_0200.FoilNativeFlow

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordFiveCycle
open RationalChordSampler ChordCountComposition ChordCadenceDrift ChordPartitionMemory
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "C" => natCast (K := QStar)

theorem sample_unique_by_reads (b : TreeN) (t : Q) (j : TreeN) (ht : 𝟘 ≤ t)
    (hl : readTick b j ≤ ofQ t) (hu : ¬ readTick b (s j) ≤ ofQ t) :
    sampleCount b t = j := by
  obtain ⟨hl',hu'⟩ := sample_until_not_next b t ht
  rcases TreeN.le_or_lt (sampleCount b t) j with h₀ | h₀
  · rcases TreeN.le_or_lt j (sampleCount b t) with h₁ | h₁
    · exact TreeN.le_antisymm h₀ h₁
    · exact False.elim (hu' (TreeR.le_trans (read_mono b (TreeN.succ_le_of_lt h₁)) hl))
  · exact False.elim (hu (TreeR.le_trans (read_mono b (TreeN.succ_le_of_lt h₀)) hl'))

theorem aligned_shift (b : TreeN) (t d : Q) (k : TreeN)
    (ht : 𝟘 ≤ t) (hd : 𝟘 ≤ d) (he : ofQ d = readTick b k) :
    sampleCount b (t+d) = sampleCount b t + k := by
  obtain ⟨hl,hu⟩ := sample_until_not_next b t ht
  apply sample_unique_by_reads b (t+d) _ (add_nonnegative ht hd)
  · rw [read_add,ofQ_add,he]
    exact TreeR.add_le_add_right _ hl
  · intro hn
    rw [← TreeN.succ_add,read_add,ofQ_add,he] at hn
    have hh := TreeR.add_le_add_right (-readTick b k) hn
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
    exact hu hh

def twoCount : TreeN := s TreeN.one
def reference : TreeN := s twoCount
def fourCount : TreeN := s reference
def arity : TreeN := r248Arity reference
def elevCount : TreeN := s (arity+arity)
def cycleBlocks : TreeN := (fourCount*twoCount)*elevCount
def cycleRounds : TreeN := (arity*arity)*arity
def rationalTick : Q := C cycleBlocks * inv (C cycleRounds)

theorem native_lambda : ffGapAdjacent reference = C fourCount * inv (C cycleRounds) := by
  have hp := TOField.natCast_pos (K := Q) (TreeN.zero_lt_succ (s reference))
  change (𝟘 : Q) < r249P reference at hp
  have hp₀ := (TOField.ne_of_lt hp).symm
  have hpp := (TOField.ne_of_lt (TOField.mul_pos hp hp)).symm
  rw [ff_foil_adjacent_native_lambda]
  unfold cycleRounds arity
  rw [TOField.natCast_mul,TOField.natCast_mul,
    TOField.inv_mul_distrib hpp hp₀,TOField.inv_mul_distrib hp₀ hp₀]
  change ((inv (r249P reference)*inv (r249P reference)))*(C fourCount*inv (r249P reference)) =
    C fourCount*((inv (r249P reference)*inv (r249P reference))*inv (r249P reference))
  simp only [mul_comm,mul_left_comm]

theorem four_eq : RationalChordSampler.four = C fourCount := by
  have h : fourCount = (TreeN.one+TreeN.one)+(TreeN.one+TreeN.one) := rfl
  rw [h]
  simp only [TOField.natCast_add,TOField.natCast_one,RationalChordSampler.four]

theorem two_square : C twoCount * C twoCount = C fourCount := by
  rw [← TOField.natCast_mul]
  rfl

theorem round_sum : C cycleRounds = C fourCount + C elevCount * C elevCount := by
  rw [← TOField.natCast_mul,← TOField.natCast_add]
  rfl

theorem round_pos : (𝟘 : Q) < C cycleRounds := by
  unfold cycleRounds
  rw [TOField.natCast_mul,TOField.natCast_mul]
  have h : (𝟘 : Q) < C arity := TOField.natCast_pos (TreeN.zero_lt_succ _)
  exact TOField.mul_pos (TOField.mul_pos h h) h

theorem lambda_complement : 𝟙 + -(ffGapAdjacent reference) =
    (C elevCount * C elevCount) * inv (C cycleRounds) := by
  have hh := mul_inv_cancel' (TOField.ne_of_lt round_pos).symm
  have hh' : C fourCount * inv (C cycleRounds) +
      (C elevCount * C elevCount) * inv (C cycleRounds) = 𝟙 := by
    rw [← right_distrib,← round_sum]
    exact hh
  rw [native_lambda,← hh',add_comm (C fourCount * inv (C cycleRounds)),add_assoc,add_neg_cancel,add_zero]

theorem tick_squared : chordSq reference = rationalTick*rationalTick := by
  unfold chordSq ffAngleEnergyQ rationalTick cycleBlocks
  rw [four_eq,lambda_complement,native_lambda]
  simp only [TOField.natCast_mul,← two_square,mul_assoc,mul_comm,mul_left_comm]

theorem tick_nonnegative : (𝟘 : Q) ≤ rationalTick :=
  TOField.mul_nonneg (TOField.natCast_nonneg _) (TOField.le_of_lt (TOField.inv_pos round_pos))

theorem tick_exact : chord reference = ofQ rationalTick := by
  have he : chord reference * chord reference = ofQ rationalTick * ofQ rationalTick := by
    rw [chord_square,tick_squared,ofQ_mul]
  exact TreeR.le_antisymm
    (r67C_le_of_sq_le _ _ (ofQ_le_ofQ tick_nonnegative) (by rw [he]; exact TreeR.le_refl _))
    (r67C_le_of_sq_le _ _ (chord_nonneg reference) (by rw [he]; exact TreeR.le_refl _))

theorem aligned_cycle : ofQ (C cycleBlocks) = readTick reference cycleRounds := by
  unfold readTick
  rw [tick_exact,← ofQ_mul]
  unfold rationalTick
  rw [mul_left_comm,mul_inv_cancel' (TOField.ne_of_lt round_pos).symm,mul_one]

theorem exact_cycle_at_any_offset (t : Q) (ht : 𝟘 ≤ t) :
    sampleCount reference (t+C cycleBlocks) = sampleCount reference t + cycleRounds :=
  aligned_shift reference t (C cycleBlocks) cycleRounds ht (TOField.natCast_nonneg _) aligned_cycle

theorem repeated_cycle_at_any_offset (t : Q) (ht : 𝟘 ≤ t) (n : TreeN) :
    sampleCount reference (t+C n*C cycleBlocks) = sampleCount reference t + n*cycleRounds := by
  have h : ofQ (C n*C cycleBlocks) = readTick reference (n*cycleRounds) := by
    rw [rational_many,read_many,aligned_cycle]
  exact aligned_shift reference t _ _ ht
    (TOField.mul_nonneg (TOField.natCast_nonneg _) (TOField.natCast_nonneg _)) h

theorem cycle_increment_at_any_offset (t : Q) (ht : 𝟘 ≤ t) :
    increment reference t (C cycleBlocks) = cycleRounds := by
  unfold increment
  rw [exact_cycle_at_any_offset t ht,TreeN.diff_add]

theorem offset_unit_increment_repeats (t : Q) (ht : 𝟘 ≤ t) :
    increment reference (t+C cycleBlocks) 𝟙 = increment reference t 𝟙 := by
  apply TreeN.add_left_cancel (k := sampleCount reference (t+C cycleBlocks))
  rw [increment_exact reference (t+C cycleBlocks) 𝟙
    (add_nonnegative ht (TOField.natCast_nonneg _)) TOField.zero_le_one]
  rw [add_assoc,add_comm (C cycleBlocks) 𝟙,← add_assoc,
    exact_cycle_at_any_offset (t+𝟙) (add_nonnegative ht TOField.zero_le_one),
    ← increment_exact reference t 𝟙 ht TOField.zero_le_one,
    exact_cycle_at_any_offset t ht,TreeN.add_assoc,TreeN.add_assoc,
    TreeN.add_comm (increment reference t 𝟙)]


theorem unit_sample_one : sampleCount reference (𝟙 : Q) = TreeN.one := by
  have hsmall : TreeN.PathLT cycleBlocks cycleRounds := by decide +kernel
  have hlarge : TreeN.PathLT cycleRounds (cycleBlocks+cycleBlocks) := by decide +kernel
  have hv := TOField.inv_pos round_pos
  have h₀ := TOField.mul_lt_mul_of_pos_left hv (TOField.natCast_lt (K := Q) hsmall)
  have h₁ := TOField.mul_lt_mul_of_pos_left hv (TOField.natCast_lt (K := Q) hlarge)
  rw [mul_comm _ (C cycleBlocks),inv_mul_cancel' (TOField.ne_of_lt round_pos).symm] at h₀
  rw [TOField.natCast_add,left_distrib,mul_comm (inv (C cycleRounds)) (C cycleBlocks),
    inv_mul_cancel' (TOField.ne_of_lt round_pos).symm] at h₁
  apply sample_unique_by_reads reference 𝟙 TreeN.one TOField.zero_le_one
  · rw [first_read,tick_exact]
    exact ofQ_le_ofQ (TOField.le_of_lt h₀)
  · change ¬ readTick reference (TreeN.one+TreeN.one) ≤ ofQ (𝟙 : Q)
    rw [read_add,first_read,tick_exact,← ofQ_add]
    intro h
    exact (TOField.not_lt_of_le (le_of_ofQ_le h)) h₁

theorem unit_increment_one_or_two (t : Q) (ht : 𝟘 ≤ t) :
    increment reference t 𝟙 = TreeN.one ∨ increment reference t 𝟙 = twoCount := by
  obtain h | h := sum_exact_or_one_more reference t 𝟙 ht TOField.zero_le_one
  · left
    unfold increment
    rw [h,unit_sample_one,TreeN.diff_add]
  · right
    unfold increment
    rw [h,unit_sample_one,← TreeN.add_succ,TreeN.diff_add]
    rfl


def extras (t : Q) : TreeN → TreeN
  | [] => TreeN.zero
  | _::n => extras t n + TreeN.diff TreeN.one (increment reference (t+C n) 𝟙)

theorem unitCount_decomposition (t : Q) (ht : 𝟘 ≤ t) (n : TreeN) :
    sampleCount reference (t+C n) = sampleCount reference t + (n+extras t n) := by
  induction n with
  | nil =>
      change sampleCount reference (t+𝟘) = sampleCount reference t + (TreeN.zero+TreeN.zero)
      rw [add_zero,TreeN.add_zero,TreeN.add_zero]
  | cons c n ih =>
      have hn : 𝟘 ≤ t+C n := add_nonnegative ht (TOField.natCast_nonneg n)
      let k := increment reference (t+C n) 𝟙
      have hk : TreeN.PathLE TreeN.one k := by
        rcases unit_increment_one_or_two (t+C n) hn with h | h
        · rw [show k = _ from h]; exact TreeN.le_refl _
        · rw [show k = _ from h]; exact TreeN.le_of_lt (TreeN.lt_succ_self _)
      have hs : c::n = n + TreeN.one := by
        change c::n = n + s TreeN.zero
        rw [TreeN.add_succ,TreeN.add_zero]
        exact congrArg (· :: n) (UnitChild.eq _ _)
      have he := increment_exact reference (t+C n) 𝟙 hn TOField.zero_le_one
      change sampleCount reference (t+C n)+k = _ at he
      have hR : C (c::n) = C n+𝟙 := by rw [hs,TOField.natCast_add,TOField.natCast_one]
      calc
        _ = sampleCount reference (t+C n)+k := by rw [hR,← add_assoc,he]
        _ = sampleCount reference (t+C n)+(TreeN.one+TreeN.diff TreeN.one k) :=
          congrArg (sampleCount reference (t+C n)+·) (TreeN.add_diff hk).symm
        _ = _ := by
          change sampleCount reference (t+C n)+(TreeN.one+TreeN.diff TreeN.one k) =
            sampleCount reference t + ((c::n)+(extras t n+TreeN.diff TreeN.one k))
          rw [ih,hs]
          simp only [TreeN.add_assoc,TreeN.add_comm,TreeN.add_left_comm]

theorem extra_blocks_each_cycle (t : Q) (ht : 𝟘 ≤ t) :
    extras t cycleBlocks = TreeN.diff cycleBlocks cycleRounds := by
  have hh := unitCount_decomposition t ht cycleBlocks
  rw [exact_cycle_at_any_offset t ht] at hh
  have he := TreeN.add_left_cancel hh
  rw [he,TreeN.diff_add]


theorem exact_extra_count (t : Q) (ht : 𝟘 ≤ t) :
    extras t cycleBlocks = s (fourCount*(arity+fourCount)) := by
  rw [extra_blocks_each_cycle t ht]
  rfl

end LocalStar.Rootless.ChordFiveCycle
