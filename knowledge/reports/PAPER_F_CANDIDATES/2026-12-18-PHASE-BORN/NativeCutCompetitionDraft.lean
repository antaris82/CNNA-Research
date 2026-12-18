import NativeSamplingMomentDraft
import Phase3_0212.C102Split

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102
open CNNA.PaperFNativeSampling
namespace CNNA.PaperFCutCompetition

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "S" => omegaHaarCompletion_scale
local notation "G" => cl104WitnessSite
local notation "K" => cl104WitnessChild
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "four" => TreeN.two

def decay (k n : TreeN) : Q := cl104PowQ (cl104AQ k) n

def damp (k : TreeN) (j : Ch k) (A : Coeff) (n : TreeN) : Coeff :=
  aadd (remove k j A) (ascale (decay k n * A j.idx) (r249Amplitude k j))

def coupling (k n : TreeN) : Q := (𝟙 + -decay k n)*inv (r249M k)

def sample (p : N) (k : TreeN) (A : Coeff) (i : Ch k) : F :=
  B p (r249Block p k [] A) (r249Eval p k [] i)

def radiation (p : N) (k : TreeN) (j : Ch k) (A : Coeff) (n : TreeN) :=
  S p (ofQ (A j.idx)) (cl104Tail p G K k n)

theorem decay_represented (k n : TreeN) :
    ofQ (decay k n) = cl104Pow (cl104A k) n := by
  rw [decay,cl104_powQ_ofQ,cl104_a_rational]

theorem actual_decay (p : N) (k n : TreeN) :
    B p (cl104U p G K) (cl104Orbit p G K k n (cl104U p G K)) = ofQ (decay k n) := by
  rw [cl104_autocorr_fwd p G K cl104_witness_separate.1 cl104_witness_separate.2,decay_represented]

theorem damp_initial (k : TreeN) (j : Ch k) (A : Coeff) : damp k j A o = A := by
  have he : decay k o = 𝟙 := rfl
  rw [damp,he,one_mul,remove_split]

theorem damp_balanced (k : TreeN) (j : Ch k) (A : Coeff) (hA : balanced k A) (n : TreeN) :
    balanced k (damp k j A n) := by
  have hd := remove_balanced k j A hA
  unfold balanced at *
  unfold damp aadd ascale
  rw [FinSum.sumC_add,FinSum.sumC_mul_left,hd,r249_amp_balanced,mul_zero,zero_add]

theorem damp_selected (k : TreeN) (j : Ch k) (A : Coeff) (n : TreeN) :
    damp k j A n j.idx = decay k n * A j.idx := by
  unfold damp aadd ascale
  rw [remove_zero,r249_amp_selected,mul_one,zero_add]

theorem damp_residual (k : TreeN) (j : Ch k) (A : Coeff) (n : TreeN) :
    remove k j (damp k j A n) = remove k j A := by
  funext i
  change damp k j A n i + -(damp k j A n j.idx * r249Amplitude k j i) = _
  rw [damp_selected]
  unfold damp aadd ascale
  rw [add_assoc,add_neg_cancel,add_zero]

theorem damp_neighbor (k : TreeN) (j i : Ch k) (hij : i ≠ j) (A : Coeff) (n : TreeN) :
    damp k j A n i.idx = A i.idx + coupling k n * A j.idx := by
  unfold damp aadd ascale remove coupling
  rw [r249_amp_other k j i hij,mul_neg,neg_neg,mul_neg,add_assoc,
    right_distrib,one_mul,neg_mul,right_distrib,neg_mul,mul_comm (A j.idx),
    mul_assoc,mul_comm (A j.idx),← mul_assoc]

theorem sample_eq (p : N) (k : TreeN) (A : Coeff) (hA : balanced k A) (i : Ch k) :
    sample p k A i = ofQ (A i.idx) := r249_eval_pair p k [] i A hA

theorem actual_reads (p : N) (k : TreeN) (j i : Ch k) (hij : i ≠ j)
    (A : Coeff) (hA : balanced k A) (n : TreeN) :
    sample p k (damp k j A n) j =
      B p (cl104U p G K) (cl104Orbit p G K k n (cl104U p G K)) * sample p k A j ∧
    sample p k (damp k j A n) i = sample p k A i + ofQ (coupling k n) * sample p k A j := by
  have hd := damp_balanced k j A hA n
  rw [sample_eq p k _ hd,sample_eq p k _ hd,sample_eq p k A hA,sample_eq p k A hA,
    damp_selected,damp_neighbor k j i hij,actual_decay,ofQ_add,ofQ_mul,ofQ_mul]
  exact ⟨rfl,rfl⟩

theorem actual_balance (p : N) (k : TreeN) (j : Ch k) (A : Coeff) (hA : balanced k A) (n : TreeN) :
    E p (r249Block p k [] (damp k j A n)) + E p (radiation p k j A n) =
      E p (r249Block p k [] A) := by
  have hd := damp_balanced k j A hA n
  rw [actual_energy_split p k j _ hd,damp_residual,damp_selected,actual_energy_split p k j A hA,
      radiation,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self p (cl104Tail p G K k n),
      cl104_tail_energy p G K cl104_witness_separate.1 cl104_witness_separate.2,
      ← decay_represented,add_assoc,ofQ_mul,ofQ_mul,ofQ_mul]
  rw [mul_mul_mul_comm (ofQ (decay k n)),left_distrib,mul_one,mul_neg,
    mul_comm (ofQ (decay k n) * _),add_comm _ (-_),← add_assoc (ofQ (A j.idx) * _ * _),add_neg_cancel,zero_add]

theorem amplitude_interval (k : TreeN) : (𝟘 : Q) < cl104AQ k ∧ cl104AQ k < 𝟙 := by
  have hp := native_outlet_amplitude_pos k
  constructor
  · apply TreeR.lt_of_ofQ_lt
    rw [ofQ_zero,← cl104_a_rational]
    exact hp
  · apply TreeR.lt_of_ofQ_lt
    rw [ofQ_one,← cl104_a_rational]
    have hpos : (𝟘 : F) < 𝟙 + -cl104A k := by
      apply c109_pos_of_mul_pos (c109_pos_add (TreeR.le_of_lt TreeR.zero_lt_one) hp)
      have he := r67C_id2 𝟙 (cl104A k)
      rw [neg_neg,one_mul] at he
      rw [← he,TreeR.lt_def,neg_zero,add_zero]
      exact (native_outlet_survival_interval k).2
    rw [TreeR.lt_def,neg_zero,add_zero] at hpos
    exact hpos

theorem decay_interval (k n : TreeN) : (𝟘 : Q) < decay k n ∧ decay k n ≤ 𝟙 := by
  obtain ⟨ha,hb⟩ := amplitude_interval k
  induction n with
  | nil => exact ⟨TOField.zero_lt_one,TOField.le_refl _⟩
  | cons d n ih =>
    cases d
    change 𝟘 < cl104AQ k * decay k n ∧ cl104AQ k * decay k n ≤ 𝟙
    have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ha) ih.2
    rw [mul_one] at hh
    exact ⟨TOField.mul_pos ha ih.1,TOField.le_trans hh (TOField.le_of_lt hb)⟩

theorem coupling_interval (k n : TreeN) :
    (𝟘 : Q) < coupling k (s n) ∧ coupling k (s n) < 𝟙 := by
  obtain ⟨ha,hb⟩ := amplitude_interval k
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ha) (decay_interval k n).2
  rw [mul_one] at hh
  have hl : decay k (s n) < 𝟙 := TOField.lt_of_le_of_lt hh hb
  have hp := TOField.add_lt_add_right (-decay k (s n)) hl
  rw [add_neg_cancel] at hp
  have hs := TOField.add_lt_add_left 𝟙 (TOField.neg_lt_neg (decay_interval k (s n)).1)
  rw [neg_zero,add_zero] at hs
  have hm : (𝟙 : Q) ≤ r249M k := by
    change (𝟙 : Q) ≤ natCast (UnitChild.only :: k)
    rw [natCast_cons]
    exact TOField.le_add_of_nonneg_right (natCast_le (TreeN.zero_le k))
  have hi := inv_le_inv (TOField.zero_lt_one : (𝟘 : Q) < 𝟙) hm
  rw [TOField.inv_one] at hi
  have hd := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp) hi
  rw [mul_one] at hd
  exact ⟨TOField.mul_pos hp (TOField.inv_pos (natCast_pos (TreeN.zero_lt_succ _))),
    TOField.lt_of_le_of_lt hd hs⟩

def axisA : Ch four := Child.first (TreeN.zero_lt_succ _)
def axisB : Ch four := Child.shift UnitChild.only (Child.first (TreeN.zero_lt_succ _))

def packet (w : Q) : Coeff
  | [] => 𝟙
  | [_] => w
  | [_,_] => -𝟙
  | _::_::_::_ => -w

theorem packet_balanced (w : Q) : balanced four (packet w) := by
  change 𝟘 + 𝟙 + w + -𝟙 + -w = 𝟘
  rw [zero_add,add_comm 𝟙 w,add_assoc w,add_neg_cancel,add_zero,add_neg_cancel]

theorem packet_equal_squares (i : TreeN) :
    packet 𝟙 i * packet 𝟙 i = packet (-𝟙) i * packet (-𝟙) i := by
  cases i with
  | nil => rfl
  | cons u i =>
    cases i with
    | nil => exact (neg_mul_neg 𝟙 𝟙).symm
    | cons v i =>
      cases i with
      | nil => rfl
      | cons w i => exact (neg_mul_neg (-𝟙) (-𝟙)).symm

theorem packet_equal_read (p : N) (i : Ch four) :
    sample p four (packet 𝟙) i * sample p four (packet 𝟙) i =
    sample p four (packet (-𝟙)) i * sample p four (packet (-𝟙)) i := by
  rw [sample_eq p _ _ (packet_balanced _),sample_eq p _ _ (packet_balanced _),
    ← ofQ_mul,← ofQ_mul,packet_equal_squares]

theorem packet_equal_energy (p : N) :
    E p (r249Block p four [] (packet 𝟙)) = E p (r249Block p four [] (packet (-𝟙))) := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    actual_qpair p _ _ _ (packet_balanced _) (packet_balanced _),
    actual_qpair p _ _ _ (packet_balanced _) (packet_balanced _)]
  unfold qpair
  exact congrArg (fun t => ofQ (factor four * t)) (FinSum.sumC_congr (fun i => packet_equal_squares i.idx))

theorem packet_equal_drain (p : N) (n : TreeN) :
    radiation p four axisA (packet 𝟙) n = radiation p four axisA (packet (-𝟙)) n := rfl

theorem packet_neighbor (p : N) (w : Q) (n : TreeN) :
    sample p four (damp four axisA (packet w) n) axisB = ofQ (w + coupling four n) := by
  have h : axisB ≠ axisA := fun e => TreeN.succ_ne_zero _ (congrArg Child.idx e)
  rw [sample_eq p four _ (damp_balanced _ _ _ (packet_balanced _) n),damp_neighbor _ _ _ h]
  change ofQ (w + coupling four n * 𝟙) = _
  rw [mul_one]

def signal (p : N) (w : Q) (n : TreeN) : F :=
  let v := sample p four (damp four axisA (packet w) n) axisB
  v*v

theorem signal_initial (p : N) : signal p 𝟙 o = 𝟙 ∧ signal p (-𝟙) o = 𝟙 := by
  unfold signal
  dsimp only
  rw [damp_initial,damp_initial,← packet_equal_read p axisB,
    sample_eq p _ _ (packet_balanced _)]
  change ofQ (𝟙 : Q) * ofQ 𝟙 = 𝟙 ∧ ofQ (𝟙 : Q) * ofQ 𝟙 = 𝟙
  rw [ofQ_one,one_mul]
  exact ⟨rfl,rfl⟩

theorem signal_split (p : N) (n : TreeN) :
    𝟘 < signal p (-𝟙) (s n) ∧ signal p (-𝟙) (s n) < 𝟙 ∧ 𝟙 < signal p 𝟙 (s n) := by
  obtain ⟨hl,hu⟩ := coupling_interval four n
  let d := coupling four (s n)
  have hp := TOField.add_lt_add_right (-d) hu
  rw [add_neg_cancel] at hp
  have hm := TOField.add_lt_add_left 𝟙 (TOField.neg_lt_neg hl)
  rw [neg_zero,add_zero] at hm
  have hx := TOField.add_lt_add_left 𝟙 hl
  rw [add_zero] at hx
  have hy : -𝟙 + d = -(𝟙 + -d) := by rw [neg_add,neg_neg]
  have h1 := TOField.mul_lt_mul_of_pos_left hp hm
  rw [mul_one] at h1
  have h2 := TOField.mul_lt_mul_of_pos_left (TOField.lt_trans TOField.zero_lt_one hx) hx
  rw [mul_one] at h2
  unfold signal
  dsimp only
  rw [packet_neighbor,packet_neighbor,← ofQ_mul,← ofQ_mul,hy,neg_mul_neg,← ofQ_zero,← ofQ_one]
  exact ⟨ofQ_lt_ofQ (TOField.mul_pos hp hp),ofQ_lt_ofQ (TOField.lt_trans h1 hm),
    ofQ_lt_ofQ (TOField.lt_trans hx h2)⟩

theorem decay_add (k m n : TreeN) :
    decay k (m+n) = decay k m * decay k n := by
  induction m with
  | nil => exact (one_mul (decay k n)).symm
  | cons d m ih =>
    cases d
    change cl104AQ k * decay k (m+n) = cl104AQ k * decay k m * decay k n
    rw [ih,mul_assoc]

theorem damp_add (k : TreeN) (j : Ch k) (A : Coeff) (m n : TreeN) :
    damp k j (damp k j A n) m = damp k j A (m+n) := by
  change aadd (remove k j (damp k j A n))
    (ascale (decay k m * damp k j A n j.idx) (r249Amplitude k j)) = _
  rw [damp_residual,damp_selected,← mul_assoc,← decay_add]
  rfl

theorem mutual_opposite (p : N) (k : TreeN) (j i : Ch k) (hij : i ≠ j)
    (A : Coeff) (hA : balanced k A) (ha : A i.idx = -A j.idx) (n : TreeN) :
    sample p k (damp k j A n) i = ofQ (𝟙 + -coupling k n) * sample p k A i ∧
    sample p k (damp k i A n) j = ofQ (𝟙 + -coupling k n) * sample p k A j := by
  rw [(actual_reads p k j i hij A hA n).2,
    (actual_reads p k i j (fun e => hij e.symm) A hA n).2,
    sample_eq p k A hA,sample_eq p k A hA,ha,ofQ_neg,ofQ_add,ofQ_one,ofQ_neg,
    right_distrib,one_mul,neg_mul_neg,right_distrib,one_mul,mul_neg,neg_mul]
  exact ⟨rfl,rfl⟩

theorem mutual_aligned (p : N) (k : TreeN) (j i : Ch k) (hij : i ≠ j)
    (A : Coeff) (hA : balanced k A) (ha : A i.idx = A j.idx) (n : TreeN) :
    sample p k (damp k j A n) i = ofQ (𝟙 + coupling k n) * sample p k A i ∧
    sample p k (damp k i A n) j = ofQ (𝟙 + coupling k n) * sample p k A j := by
  rw [(actual_reads p k j i hij A hA n).2,
    (actual_reads p k i j (fun e => hij e.symm) A hA n).2,
    sample_eq p k A hA,sample_eq p k A hA,ha,ofQ_add,ofQ_one,right_distrib,one_mul]
  exact ⟨rfl,rfl⟩

end CNNA.PaperFCutCompetition
