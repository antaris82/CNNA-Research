import RationalChordSampler
import ParallelClockWord

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordCountComposition
open Energy FTree Ground RationalChordSampler
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "F" => TreeR QStar

def readTick (b j : TreeN) : F := ofQ (natCast j) * chord b

theorem chord_nonneg (b : TreeN) : (𝟘 : F) ≤ chord b := by
  unfold chord
  have hp : (𝟘 : Q) ≤ RationalChordSampler.four := by
    unfold RationalChordSampler.four
    have h : (𝟘 : Q) ≤ 𝟙+𝟙 := by
      have h := TOField.add_le_add (K := Q) TOField.zero_le_one TOField.zero_le_one
      rw [zero_add] at h
      exact h
    have hh := TOField.add_le_add h h
    rw [zero_add] at hh
    exact hh
  exact r84C_mul_nonneg (ofQ_le_ofQ hp) (r84C_sqrtR_nonneg _)

theorem read_add (b m n : TreeN) : readTick b (m+n) = readTick b m + readTick b n := by
  unfold readTick
  rw [TOField.natCast_add,ofQ_add,right_distrib]

theorem read_mono (b : TreeN) {m n : TreeN} (h : TreeN.PathLE m n) :
    readTick b m ≤ readTick b n := by
  unfold readTick
  rw [mul_comm _ (chord b),mul_comm _ (chord b)]
  exact TreeR.mul_le_mul_of_nonneg_left (chord_nonneg b)
    (ofQ_le_ofQ (TOField.natCast_le h))

theorem before_next_read (b : TreeN) (t : Q) (ht : 𝟘 ≤ t) :
    ofQ t ≤ readTick b (s (sampleCount b t)) := by
  have h := (sample_square_certificate b t ht).2
  have hc : (𝟘 : F) ≤ readTick b (s (sampleCount b t)) :=
    r84C_mul_nonneg (ofQ_le_ofQ (TOField.natCast_nonneg _)) (chord_nonneg b)
  apply r67C_le_of_sq_le _ _ hc
  unfold readTick
  rw [← r84C_idP, chord_square, ← ofQ_mul, ← ofQ_mul, ← ofQ_mul]
  exact ofQ_le_ofQ (TOField.le_of_lt h)

theorem sum_bounds (b : TreeN) (t u : Q) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) :
    TreeN.PathLE (sampleCount b t + sampleCount b u) (sampleCount b (t+u)) ∧
    TreeN.PathLE (sampleCount b (t+u)) (s (sampleCount b t + sampleCount b u)) := by
  let m := sampleCount b t
  let n := sampleCount b u
  let k := sampleCount b (t+u)
  obtain ⟨hl,hnl⟩ := sample_until_not_next b t ht
  obtain ⟨hr,_⟩ := sample_until_not_next b u hu
  have htu := TOField.add_le_add ht hu
  rw [zero_add] at htu
  obtain ⟨hk,hnk⟩ := sample_until_not_next b (t+u) htu
  have hlo : readTick b (m+n) ≤ ofQ (t+u) := by
    rw [read_add,ofQ_add]
    exact TreeR.add_le_add hl hr
  constructor
  · rcases TreeN.le_or_lt (m+n) k with h | h
    · exact h
    · exact False.elim (hnk (TreeR.le_trans (read_mono b (TreeN.succ_le_of_lt h)) hlo))
  · rcases TreeN.le_or_lt k (s (m+n)) with h | h
    · exact h
    · have h' : TreeN.PathLE (s m + s n) k := by
        rw [TreeN.succ_add,TreeN.add_succ]
        exact TreeN.succ_le_of_lt h
      have hb := TreeR.le_trans (read_mono b h') hk
      rw [read_add,ofQ_add] at hb
      have hd := TreeR.le_trans hb (TreeR.add_le_add_left (ofQ t) (before_next_read b u hu))
      have he := TreeR.add_le_add_right (-readTick b (s n)) hd
      rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at he
      exact False.elim (hnl he)

theorem sum_exact_or_one_more (b : TreeN) (t u : Q) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) :
    sampleCount b (t+u) = sampleCount b t + sampleCount b u ∨
    sampleCount b (t+u) = s (sampleCount b t + sampleCount b u) := by
  obtain ⟨hl,hu'⟩ := sum_bounds b t u ht hu
  rcases TreeN.le_or_lt (sampleCount b (t+u)) (sampleCount b t + sampleCount b u) with h | h
  · exact Or.inl (TreeN.le_antisymm h hl)
  · exact Or.inr (TreeN.le_antisymm hu' (TreeN.succ_le_of_lt h))


theorem carry_iff_square (b : TreeN) (t u : Q) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) :
    sampleCount b (t+u) = s (sampleCount b t + sampleCount b u) ↔
      sq (s (sampleCount b t + sampleCount b u)) * chordSq b ≤ (t+u)*(t+u) := by
  have hh := TOField.add_le_add ht hu
  rw [zero_add] at hh
  have h := sample_square_certificate b (t+u) hh
  constructor
  · intro hc
    rw [← hc]
    exact h.1
  · intro hc
    rcases sum_exact_or_one_more b t u ht hu with h₀ | h₁
    · exact False.elim (h.2 (h₀.symm ▸ hc))
    · exact h₁

open ParallelClockWord
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair

theorem issued_add (bs : List Block) (m n : TreeN) :
    issuedCuts bs (m+n) = issuedCuts bs n ++ issuedCuts bs m := by
  induction m with
  | nil => exact (List.append_nil _).symm
  | cons c m ih =>
      change issuedCuts bs (m+n) ++ primitiveCuts bs =
        issuedCuts bs n ++ (issuedCuts bs m ++ primitiveCuts bs)
      rw [ih,List.append_assoc]

def sampledCuts (bs : List Block) (b : TreeN) (t : Q) : List OmegaHaarAnchorIndex :=
  issuedCuts bs (sampleCount b t)

theorem composition_word (bs : List Block) (b : TreeN) (t u : Q) (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) :
    sampledCuts bs b (t+u) = sampledCuts bs b t ++ sampledCuts bs b u ∨
    sampledCuts bs b (t+u) =
      (sampledCuts bs b t ++ sampledCuts bs b u) ++ primitiveCuts bs := by
  rcases sum_exact_or_one_more b t u ht hu with h | h
  · left
    unfold sampledCuts
    rw [h, TreeN.add_comm, issued_add]
  · right
    unfold sampledCuts
    rw [h]
    change issuedCuts bs (sampleCount b t + sampleCount b u) ++ primitiveCuts bs = _
    rw [TreeN.add_comm,issued_add]

theorem repeat_add_count (p : N) (bs : List Block) (m n : TreeN) (x : H p) :
    repeatOp (run p bs) (m+n) x =
      repeatOp (run p bs) m (repeatOp (run p bs) n x) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
      change run p bs (repeatOp (run p bs) (m+n) x) =
        run p bs (repeatOp (run p bs) m (repeatOp (run p bs) n x))
      rw [ih]

theorem repeat_distance_energy (p : N) (bs : List Block) (m : TreeN) (x y : H p) :
    E p (D p (repeatOp (run p bs) m x) (repeatOp (run p bs) m y)) = E p (D p x y) := by
  simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,repeat_pair]

def sample (p : N) (bs : List Block) (b : TreeN) (t : Q) (x : H p) : H p :=
  repeatOp (run p bs) (sampleCount b t) x

theorem composition_error (p : N) (bs : List Block) (b : TreeN) (t u : Q)
    (ht : 𝟘 ≤ t) (hu : 𝟘 ≤ u) (x : H p) :
    E p (D p (sample p bs b (t+u) x) (sample p bs b u (sample p bs b t x))) = 𝟘 ∨
    E p (D p (sample p bs b (t+u) x) (sample p bs b u (sample p bs b t x))) =
       E p (D p (run p bs x) x) := by
  let f := run p bs
  let m := sampleCount b t + sampleCount b u
  have hc : sample p bs b u (sample p bs b t x) = repeatOp f m x := by
    unfold sample m f
    rw [TreeN.add_comm,repeat_add_count]
  rw [hc]
  rcases sum_exact_or_one_more b t u ht hu with h | h
  · left
    change E p (D p (repeatOp f (sampleCount b (t+u)) x) (repeatOp f m x)) = 𝟘
    rw [h,(omegaHaarCompletion_difference_zero_iff p _ _).2 rfl,
      ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
  · right
    change E p (D p (repeatOp f (sampleCount b (t+u)) x) (repeatOp f m x)) = _
    rw [h]
    change E p (D p (repeatOp f (TreeN.one + m) x) (repeatOp f m x)) = _
    rw [TreeN.add_comm,repeat_add_count]
    exact repeat_distance_energy p bs m (f x) x

end LocalStar.Rootless.ChordCountComposition
