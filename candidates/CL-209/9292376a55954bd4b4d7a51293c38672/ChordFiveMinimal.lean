import ChordFiveCycle

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordFiveMinimal
open ChordFiveCycle ChordCadenceDrift ChordPartitionMemory ChordCountComposition RationalChordSampler
local notation "Q" => QStar
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "C" => natCast (K := QStar)
set_option maxRecDepth 8192

def count (t : Q) (n : TreeN) : TreeN := sampleCount reference (t+C n)
def out (t : Q) (n : TreeN) : TreeN := increment reference (t+C n) 𝟙

theorem cast_succ (n : TreeN) : C (s n) = C n+𝟙 := by
  change C (TreeN.one+n) = _
  rw [TOField.natCast_add,TOField.natCast_one,add_comm]

theorem count_succ (t : Q) (ht : 𝟘 ≤ t) (n : TreeN) :
    count t (s n) = count t n+out t n := by
  unfold count out
  rw [cast_succ,← add_assoc]
  exact (increment_exact reference (t+C n) 𝟙
    (add_nonnegative ht (TOField.natCast_nonneg _)) TOField.zero_le_one).symm

theorem block_repetition (t : Q) (ht : 𝟘 ≤ t) (P : TreeN)
    (period : ∀ n : TreeN, out t (P+n) = out t n) :
    ∀ n : TreeN, count t (n*P) = count t o + n*TreeN.diff (count t o) (count t P) := by
  let k := TreeN.diff (count t o) (count t P)
  have hPG : count t o + k = count t P := by
    unfold k count
    change sampleCount reference (t+𝟘) +
      TreeN.diff (sampleCount reference (t+𝟘)) (sampleCount reference (t+C P)) =
        sampleCount reference (t+C P)
    simp only [add_zero]
    exact increment_exact reference t (C P) ht (TOField.natCast_nonneg _)
  have shift (n : TreeN) : count t (P+n) = count t n+k := by
    induction n with
    | nil =>
        change count t (P+o) = count t o+k
        rw [TreeN.add_zero,hPG]
    | cons c n ih =>
        cases c
        change count t (P+s n) = count t (s n)+k
        rw [TreeN.add_succ,count_succ t ht,count_succ t ht,period,ih,
          TreeN.add_assoc,TreeN.add_assoc,TreeN.add_comm k]
  intro n
  induction n with
  | nil => change count t o = count t o+o; rw [TreeN.add_zero]
  | cons c n ih =>
      cases c
      change count t (s n*P) = count t o+s n*k
      rw [TreeN.succ_mul,shift,ih,TreeN.succ_mul,TreeN.add_assoc,TreeN.add_comm (n*k)]

theorem cross_mul_of_period (t : Q) (ht : 𝟘 ≤ t) (P : TreeN)
    (period : ∀ n : TreeN, out t (P+n) = out t n) :
    cycleRounds*P = cycleBlocks*TreeN.diff (count t o) (count t P) := by
  let k := TreeN.diff (count t o) (count t P)
  have h := shifted_cadence_bounded reference t (C P) (count t o) k
    ht (TOField.natCast_nonneg _) (by
      intro n
      rw [← TOField.natCast_mul]
      exact block_repetition t ht P period n)
  have he := cadence_alignment reference (C P) k (TOField.natCast_nonneg _) h
  unfold readTick at he
  rw [tick_exact,← ofQ_mul] at he
  have he' := ofQ_injective he
  unfold rationalTick at he'
  have hh := congrArg (· * C cycleRounds) he'
  rw [mul_assoc, mul_assoc (C cycleBlocks),inv_mul_cancel' (TOField.ne_of_lt round_pos).symm,mul_one] at hh
  apply TOField.natCast_injective (K := Q)
  rw [TOField.natCast_mul,TOField.natCast_mul,mul_comm (C cycleRounds),mul_comm (C cycleBlocks)]
  exact hh

def leftCoefficient : TreeN := (arity+fourCount)*(s twoCount)
def rightCoefficient : TreeN := elevCount + fourCount*twoCount

theorem bezout : cycleBlocks*leftCoefficient = TreeN.one+cycleRounds*rightCoefficient := by
  rfl

theorem period_multiple_from_cross {P k : TreeN} (h : cycleRounds*P=cycleBlocks*k) :
    ∃ j : TreeN, P = cycleBlocks*j := by
  let u := leftCoefficient*P
  let v := rightCoefficient*k
  have hv : cycleBlocks*u = P+cycleBlocks*v := by
    change cycleBlocks*(leftCoefficient*P) = P+cycleBlocks*(rightCoefficient*k)
    rw [← TreeN.mul_assoc,bezout,TreeN.right_distrib,TreeN.one_mul,
      TreeN.mul_assoc,TreeN.mul_comm rightCoefficient P,← TreeN.mul_assoc,h,TreeN.mul_assoc,
      TreeN.mul_comm k rightCoefficient]
  have hc : TreeN.PathLT o cycleBlocks := TreeN.zero_lt_succ _
  have hlu : TreeN.PathLE v u := by
    rcases TreeN.le_or_lt v u with he | hl
    · exact he
    · have ha := TreeN.mul_lt_mul_left hc hl
      rw [hv] at ha
      have hb : TreeN.PathLE (cycleBlocks*v) (P+cycleBlocks*v) :=
        TreeN.le_add_left _ _
      exact False.elim (TreeN.not_lt_of_le hb ha)
  let j := TreeN.diff v u
  have hj : v+j=u := TreeN.add_diff hlu
  refine ⟨j,?_⟩
  rw [← hj,TreeN.left_distrib,TreeN.add_comm (cycleBlocks*v)] at hv
  exact (TreeN.add_right_cancel hv).symm

theorem every_period_multiple (t : Q) (ht : 𝟘 ≤ t) (P : TreeN)
    (period : ∀ n : TreeN, out t (P+n) = out t n) :
    ∃ j : TreeN, P = cycleBlocks*j :=
  period_multiple_from_cross (cross_mul_of_period t ht P period)

theorem no_short_period (t : Q) (ht : 𝟘 ≤ t) (P : TreeN)
    (hp : TreeN.PathLT o P) (hs : TreeN.PathLT P cycleBlocks) :
    ¬ ∀ n : TreeN, out t (P+n) = out t n := by
  intro h
  obtain ⟨j,hj⟩ := every_period_multiple t ht P h
  cases j with
  | nil =>
      rw [hj] at hp
      change TreeN.PathLT o (cycleBlocks*o) at hp
      rw [TreeN.mul_zero] at hp
      exact TreeN.lt_irrefl _ hp
  | cons c j =>
      have hl : TreeN.PathLE TreeN.one (c::j) :=
        TreeN.PathLE.succ_le _ _ (TreeN.zero_le _)
      have hh := TreeN.mul_le_mul_left cycleBlocks hl
      rw [TreeN.mul_one,← hj] at hh
      exact TreeN.not_lt_of_le hh hs

theorem actual_cycle_period (t : Q) (ht : 𝟘 ≤ t) :
    ∀ n : TreeN, out t (cycleBlocks+n) = out t n := by
  intro n
  unfold out
  rw [TOField.natCast_add,add_comm (C cycleBlocks) (C n),← add_assoc]
  exact offset_unit_increment_repeats (t+C n) (add_nonnegative ht (TOField.natCast_nonneg _))

theorem determinism_repeats_tail {S : Type} (state : TreeN → S) (step : S → S)
    (run : ∀ n, state (s n) = step (state n)) {a b : TreeN} (h : state a = state b) :
    ∀ n : TreeN, state (a+n) = state (b+n) := by
  intro n
  induction n with
  | nil =>
      change state (a+o) = state (b+o)
      rw [TreeN.add_zero,TreeN.add_zero,h]
  | cons c n ih =>
      cases c
      change state (a+s n) = state (b+s n)
      rw [TreeN.add_succ,TreeN.add_succ,run,run,ih]

theorem different_cycle_phases_different_states {S : Type} (t : Q) (ht : 𝟘 ≤ t)
    (state : TreeN → S) (step : S → S) (emit : S → TreeN)
    (run : ∀ n, state (s n) = step (state n))
    (correct : ∀ n, emit (state n) = out t n)
    {a b : TreeN} (hab : TreeN.PathLT a b) (hb : TreeN.PathLT b cycleBlocks) :
    state a ≠ state b := by
  intro hs
  obtain ⟨j,hj⟩ := TreeN.exists_of_lt hab
  let P := s j
  have hP : TreeN.PathLT P cycleBlocks := by
    apply TreeN.lt_of_le_of_lt (b := b) _ hb
    change TreeN.PathLE P b
    rw [hj]
    exact TreeN.le_add_left _ _
  have hperiod : ∀ n, out (t+C a) (P+n) = out (t+C a) n := by
    intro n
    have hh := congrArg emit (determinism_repeats_tail state step run hs n)
    rw [correct,correct,hj,TreeN.add_assoc] at hh
    unfold out at hh ⊢
    rw [TOField.natCast_add,TOField.natCast_add,← add_assoc,← add_assoc] at hh
    exact hh.symm
  exact no_short_period (t+C a) (add_nonnegative ht (TOField.natCast_nonneg _))
    P (TreeN.zero_lt_succ _) hP hperiod

end LocalStar.Rootless.ChordFiveMinimal
