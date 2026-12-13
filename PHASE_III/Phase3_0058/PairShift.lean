import Phase3_0056.AdjointReturn
import Phase3_0009.ProjectionLimits

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3bhShiftName (f : TreeN → CSeq QStar) : TreeN → CSeq QStar
  | [] => constSeq 𝟘
  | _::n => f n

def p3bhShiftStreams (c : P3gStreams) : P3gStreams :=
  ⟨p3bhShiftName c.evenName,p3bhShiftName c.oddName⟩

def p3bhBackStreams (c : P3gStreams) : P3gStreams :=
  ⟨fun n => c.evenName (TreeN.succ n),fun n => c.oddName (TreeN.succ n)⟩

theorem p3bh_shift_square (c : P3gStreams) (n : TreeN) :
    p3gSquareSum (p3gStreamCoeff (p3bhShiftStreams c)) (p3gTwice (TreeN.succ n)) =
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice n) := by
  induction n with
  | nil =>
    rw [p3g_block_square_step]
    change (𝟘 : TreeR QStar)*𝟘 + (𝟘*𝟘+𝟘) = 𝟘
    simp only [zero_mul,zero_add]
  | cons u n ih =>
    cases u
    change p3gSquareSum (p3gStreamCoeff (p3bhShiftStreams c)) (p3gTwice (TreeN.succ (TreeN.succ n))) =
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice (TreeN.succ n))
    rw [p3g_block_square_step (p3bhShiftStreams c) (TreeN.succ n),p3g_block_square_step c n,ih] <;> rfl

theorem p3bh_back_square (c : P3gStreams) (n : TreeN) :
    p3gSquareSum (p3gStreamCoeff (p3bhBackStreams c)) (p3gTwice n) +
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice TreeN.one) =
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice (TreeN.succ n)) := by
  induction n with
  | nil =>
    change (𝟘 : TreeR QStar) + p3gSquareSum (p3gStreamCoeff c) (p3gTwice TreeN.one) = _
    rw [zero_add]; rfl
  | cons u n ih =>
    cases u
    change p3gSquareSum (p3gStreamCoeff (p3bhBackStreams c)) (p3gTwice (TreeN.succ n)) +
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice TreeN.one) =
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice (TreeN.succ (TreeN.succ n)))
    rw [p3g_block_square_step (p3bhBackStreams c) n,p3g_block_square_step c (TreeN.succ n)]
    change (TreeR.mkR (c.oddName (TreeN.succ n))*TreeR.mkR (c.oddName (TreeN.succ n)) +
      (TreeR.mkR (c.evenName (TreeN.succ n))*TreeR.mkR (c.evenName (TreeN.succ n)) +
        p3gSquareSum (p3gStreamCoeff (p3bhBackStreams c)) (p3gTwice n))) +
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice TreeN.one) = _
    rw [add_assoc,add_assoc,ih]

private theorem p3bh_cancel_common (a b c : TreeR QStar) :
    a + -b = (a+c) + -(b+c) := by
  rw [neg_add,add_assoc,← add_assoc c (-b),add_comm c (-b),add_assoc,add_neg_cancel,add_zero]

def p3bhShiftBlock (D : P3gBlockData) : P3gBlockData :=
  ⟨p3bhShiftStreams D.streams,fun k => TreeN.succ (D.modulus k),by
    intro k n m hn hm
    cases n with
    | nil => cases hn
    | cons u n =>
      cases u
      cases m with
      | nil => cases hm
      | cons v m =>
        cases v
        change TreeN.PathLE (TreeN.succ (D.modulus k)) (TreeN.succ n) at hn
        change TreeN.PathLE (TreeN.succ n) (TreeN.succ m) at hm
        change p3gSquareSum (p3gStreamCoeff (p3bhShiftStreams D.streams)) (p3gTwice (TreeN.succ m)) +
          -p3gSquareSum (p3gStreamCoeff (p3bhShiftStreams D.streams)) (p3gTwice (TreeN.succ n)) ≤ _
        rw [p3bh_shift_square,p3bh_shift_square]
        exact D.tail k n m (by cases hn with | succ_le _ _ h => exact h) (by cases hm with | succ_le _ _ h => exact h)⟩

def p3bhBackBlock (D : P3gBlockData) : P3gBlockData :=
  ⟨p3bhBackStreams D.streams,D.modulus,by
    intro k n m hn hm
    change p3gSquareSum (p3gStreamCoeff (p3bhBackStreams D.streams)) (p3gTwice m) +
      -p3gSquareSum (p3gStreamCoeff (p3bhBackStreams D.streams)) (p3gTwice n) ≤ _
    rw [p3bh_cancel_common _ _ (p3gSquareSum (p3gStreamCoeff D.streams) (p3gTwice TreeN.one)),p3bh_back_square,p3bh_back_square]
    exact D.tail k (TreeN.succ n) (TreeN.succ m) (TreeN.le_trans hn (TreeN.le_succ n)) (TreeN.PathLE.succ_le UnitChild.only UnitChild.only hm)⟩

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "L" => p3gBlockLimit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "E" => omegaHaarCompletion_pair o

def p3bhPairShift : V → V :=
  Quotient.lift (fun D => p3hPairClass o b x ρ (p3bhShiftBlock D)) (by
    intro D F he
    apply Quotient.sound
    apply p3g_block_limit_congr o b x ρ
    intro i
    have h := p3g_block_limit_injective_classes o b x ρ D F he
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3g_stream_even,p3g_stream_even]
      cases n with
      | nil => rfl
      | cons u n =>
        cases u
        exact (p3g_stream_even D.streams n).symm.trans ((h (p3gTwice n)).trans (p3g_stream_even F.streams n))
    · rw [p3g_stream_odd,p3g_stream_odd]
      cases n with
      | nil => rfl
      | cons u n =>
        cases u
        exact (p3g_stream_odd D.streams n).symm.trans ((h (TreeN.succ (p3gTwice n))).trans (p3g_stream_odd F.streams n)))

def p3bhPairBack : V → V :=
  Quotient.lift (fun D => p3hPairClass o b x ρ (p3bhBackBlock D)) (by
    intro D F he
    apply Quotient.sound
    apply p3g_block_limit_congr o b x ρ
    intro i
    have h := p3g_block_limit_injective_classes o b x ρ D F he
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3g_stream_even,p3g_stream_even]
      exact (p3g_stream_even D.streams (TreeN.succ n)).symm.trans ((h (p3gTwice (TreeN.succ n))).trans (p3g_stream_even F.streams (TreeN.succ n)))
    · rw [p3g_stream_odd,p3g_stream_odd]
      exact (p3g_stream_odd D.streams (TreeN.succ n)).symm.trans ((h (TreeN.succ (p3gTwice (TreeN.succ n)))).trans (p3g_stream_odd F.streams (TreeN.succ n))))

local notation "T" => p3bhPairShift o b x ρ
local notation "S" => p3bhPairBack o b x ρ

theorem p3bh_shift_zero (A : V) : c (T A) TreeN.zero = 𝟘 := by
  induction A using Quotient.ind with
  | _ D =>
    change E (p3fUnitIncrement o b (x::ρ) TreeN.zero) (L (p3bhShiftBlock D)) = 𝟘
    rw [p3g_block_limit_coefficient] <;> rfl

theorem p3bh_shift_one (A : V) : c (T A) TreeN.one = 𝟘 := by
  induction A using Quotient.ind with
  | _ D =>
    change E (p3fUnitIncrement o b (x::ρ) TreeN.one) (L (p3bhShiftBlock D)) = 𝟘
    rw [p3g_block_limit_coefficient] <;> rfl

theorem p3bh_shift_even (A : V) (n : TreeN) :
    c (T A) (p3gTwice (TreeN.succ n)) = c A (p3gTwice n) := by
  induction A using Quotient.ind with
  | _ D =>
    change E (p3fUnitIncrement o b (x::ρ) (p3gTwice (TreeN.succ n))) (L (p3bhShiftBlock D)) =
      E (p3fUnitIncrement o b (x::ρ) (p3gTwice n)) (L D)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient,p3g_stream_even,p3g_stream_even] <;> rfl

theorem p3bh_shift_odd (A : V) (n : TreeN) :
    c (T A) (TreeN.succ (p3gTwice (TreeN.succ n))) = c A (TreeN.succ (p3gTwice n)) := by
  induction A using Quotient.ind with
  | _ D =>
    change E (p3fUnitIncrement o b (x::ρ) (TreeN.succ (p3gTwice (TreeN.succ n)))) (L (p3bhShiftBlock D)) =
      E (p3fUnitIncrement o b (x::ρ) (TreeN.succ (p3gTwice n))) (L D)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient,p3g_stream_odd,p3g_stream_odd] <;> rfl

theorem p3bh_back_shift (A : V) : S (T A) = A := by
  induction A using Quotient.ind with
  | _ D =>
    apply p3h_pair_realize_injective o b x ρ
    change L (p3bhBackBlock (p3bhShiftBlock D)) = L D
    apply p3g_block_limit_congr o b x ρ
    intro i
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3g_stream_even,p3g_stream_even] <;> rfl
    · rw [p3g_stream_odd,p3g_stream_odd] <;> rfl

theorem p3bh_shift_add (A B : V) : T (p3hPairAdd o b x ρ A B) = p3hPairAdd o b x ρ (T A) (T B) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T (p3hPairAdd o b x ρ A B)) i = c (p3hPairAdd o b x ρ (T A) (T B)) i
  have ha (X Y : V) (j : TreeN) : c (p3hPairAdd o b x ρ X Y) j = c X j + c Y j := by
    unfold p3iPairCoefficient
    rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_right]
  rw [ha]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil => rw [show p3gTwice [] = TreeN.zero from rfl,p3bh_shift_zero,p3bh_shift_zero,p3bh_shift_zero,zero_add]
    | cons u n =>
      cases u
      change c (T (p3hPairAdd o b x ρ A B)) (p3gTwice (TreeN.succ n)) = c (T A) (p3gTwice (TreeN.succ n)) + c (T B) (p3gTwice (TreeN.succ n))
      rw [p3bh_shift_even,p3bh_shift_even,p3bh_shift_even,ha]
  · cases n with
    | nil => rw [show TreeN.succ (p3gTwice []) = TreeN.one from rfl,p3bh_shift_one,p3bh_shift_one,p3bh_shift_one,zero_add]
    | cons u n =>
      cases u
      change c (T (p3hPairAdd o b x ρ A B)) (TreeN.succ (p3gTwice (TreeN.succ n))) = c (T A) (TreeN.succ (p3gTwice (TreeN.succ n))) + c (T B) (TreeN.succ (p3gTwice (TreeN.succ n)))
      rw [p3bh_shift_odd,p3bh_shift_odd,p3bh_shift_odd,ha]

theorem p3bh_shift_energy (A : V) : omegaHaarCompletion_energy o (R (T A)) = omegaHaarCompletion_energy o (R A) := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_energy o (L (p3bhShiftBlock D)) = omegaHaarCompletion_energy o (L D)
    have h := p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ (p3bhShiftBlock D))
    have h' : TreeR.ConvergesTo (fun n => omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) (p3bhShiftBlock D) (TreeN.succ n)))
        (omegaHaarCompletion_energy o (L (p3bhShiftBlock D))) := by
      intro k
      obtain ⟨N,hN⟩ := h k
      exact ⟨N,fun n hn => hN (TreeN.succ n) (TreeN.le_trans hn (TreeN.le_succ n))⟩
    have he : (fun n => omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) (p3bhShiftBlock D) (TreeN.succ n))) =
        (fun n => omegaHaarCompletion_energy o (p3gBlockPartial o b (x::ρ) D n)) := by
      funext n
      rw [p3g_block_partial_energy,p3g_block_partial_energy]
      exact p3bh_shift_square D.streams n
    rw [he] at h'
    exact TreeR.limit_unique h' (p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ D))

theorem p3bh_shift_pair (A B : V) : E (R (T A)) (R (T B)) = E (R A) (R B) := by
  unfold omegaHaarCompletion_pair
  rw [← p3h_pair_realize_add,← p3bh_shift_add,p3bh_shift_energy,p3bh_shift_energy,p3bh_shift_energy,p3h_pair_realize_add]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bhShiftName
#print axioms LocalStar.Rootless.p3bhShiftStreams
#print axioms LocalStar.Rootless.p3bhBackStreams
#print axioms LocalStar.Rootless.p3bh_shift_square
#print axioms LocalStar.Rootless.p3bh_back_square
#print axioms LocalStar.Rootless.p3bhShiftBlock
#print axioms LocalStar.Rootless.p3bhBackBlock
#print axioms LocalStar.Rootless.p3bhPairShift
#print axioms LocalStar.Rootless.p3bhPairBack
#print axioms LocalStar.Rootless.p3bh_shift_zero
#print axioms LocalStar.Rootless.p3bh_shift_one
#print axioms LocalStar.Rootless.p3bh_shift_even
#print axioms LocalStar.Rootless.p3bh_shift_odd
#print axioms LocalStar.Rootless.p3bh_back_shift
#print axioms LocalStar.Rootless.p3bh_shift_add
#print axioms LocalStar.Rootless.p3bh_shift_energy
#print axioms LocalStar.Rootless.p3bh_shift_pair
