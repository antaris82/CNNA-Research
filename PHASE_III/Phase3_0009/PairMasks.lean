import Phase3_0004.ChainGeometry
import Phase3_0007.SquareSeries
import Phase3_0008.PairSpace
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G548HaarCompletionDiagonal
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G551HaarCompletionReminimization
import Rootless_Global.G0j40PinnedRealEnergyAlgebra
import Phase3_0008.PairSpaceLaws
import Phase3_0007.PairedSeries
import Phase3_0006.ChainHilbert
import Phase3_0002.Independence
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G555HaarCompletionExactOrthogonality
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3iAddressIndex (a : TreeN × Bool) : TreeN :=
  if a.2 then TreeN.succ (p3gTwice a.1) else p3gTwice a.1

private theorem p3i_address_step (a : TreeN × Bool) :
    p3iAddressIndex (TreeN.succ a.1,a.2) = TreeN.succ (TreeN.succ (p3iAddressIndex a)) := by
  cases a with
  | mk k s => cases s <;> rfl

theorem p3i_address_reconstruct : (i : TreeN) → p3iAddressIndex (p3gPairAddress i) = i
  | [] => rfl
  | u::[] => by cases u; rfl
  | u::v::n => by
    cases u; cases v
    change p3iAddressIndex (TreeN.succ (p3gPairAddress n).1,(p3gPairAddress n).2) = TreeN.succ (TreeN.succ n)
    rw [p3i_address_step,p3i_address_reconstruct n]

theorem p3i_index_cases (i : TreeN) : (∃ n, i = p3gTwice n) ∨ (∃ n, i = TreeN.succ (p3gTwice n)) := by
  have h := p3i_address_reconstruct i
  cases e : (p3gPairAddress i).2 with
  | false =>
    unfold p3iAddressIndex at h
    rw [e] at h
    exact Or.inl ⟨(p3gPairAddress i).1,h.symm⟩
  | true =>
    unfold p3iAddressIndex at h
    rw [e] at h
    exact Or.inr ⟨(p3gPairAddress i).1,h.symm⟩

def p3iSelectName (s : Bool) (c : CSeq QStar) : CSeq QStar := if s then c else constSeq 𝟘

def p3iMaskStreams (c : P3gStreams) (s : TreeN → Bool) : P3gStreams :=
  ⟨fun n => p3iSelectName (s (p3gTwice n)) (c.evenName n),
    fun n => p3iSelectName (s (TreeN.succ (p3gTwice n))) (c.oddName n)⟩

theorem p3i_mask_coeff (c : P3gStreams) (s : TreeN → Bool) (i : TreeN) :
    p3gStreamCoeff (p3iMaskStreams c s) i = if s i then p3gStreamCoeff c i else 𝟘 := by
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3g_stream_even,p3g_stream_even]
    show TreeR.mkR (p3iSelectName (s (p3gTwice n)) (c.evenName n)) = _; unfold p3iSelectName
    cases s (p3gTwice n) <;> rfl
  · rw [p3g_stream_odd,p3g_stream_odd]
    show TreeR.mkR (p3iSelectName (s (TreeN.succ (p3gTwice n))) (c.oddName n)) = _; unfold p3iSelectName
    cases s (TreeN.succ (p3gTwice n)) <;> rfl

theorem p3i_mask_square_le (c : P3gStreams) (s : TreeN → Bool) (i : TreeN) :
    p3gStreamCoeff (p3iMaskStreams c s) i * p3gStreamCoeff (p3iMaskStreams c s) i ≤ p3gStreamCoeff c i * p3gStreamCoeff c i := by
  rw [p3i_mask_coeff]
  cases s i with
  | false => change (𝟘 : TreeR QStar)*𝟘 ≤ _; rw [zero_mul]; exact omegaReal_square_nonneg _
  | true => exact TreeR.le_refl _

private theorem p3i_square_step (c : P3gStreams) (n m : TreeN) :
    p3gSquareSum (p3gStreamCoeff c) (p3gTwice (TreeN.succ m)) + -p3gSquareSum (p3gStreamCoeff c) (p3gTwice n) =
      (p3gStreamCoeff c (TreeN.succ (p3gTwice m))*p3gStreamCoeff c (TreeN.succ (p3gTwice m)) +
       p3gStreamCoeff c (p3gTwice m)*p3gStreamCoeff c (p3gTwice m)) +
      (p3gSquareSum (p3gStreamCoeff c) (p3gTwice m) + -p3gSquareSum (p3gStreamCoeff c) (p3gTwice n)) := by
  simp only [p3g_block_square_step,p3g_stream_odd,p3g_stream_even,add_assoc]

theorem p3i_mask_tail_le (c : P3gStreams) (s : TreeN → Bool) (n m : TreeN) (hn : TreeN.PathLE n m) :
    p3gSquareSum (p3gStreamCoeff (p3iMaskStreams c s)) (p3gTwice m) + -p3gSquareSum (p3gStreamCoeff (p3iMaskStreams c s)) (p3gTwice n) ≤
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice m) + -p3gSquareSum (p3gStreamCoeff c) (p3gTwice n) := by
  obtain ⟨d,rfl⟩ := TreeN.exists_of_le hn
  try clear hn
  induction d with
  | nil => rw [show n + ([] : TreeN) = n from TreeN.add_zero n,add_neg_cancel,add_neg_cancel]; exact TreeR.le_refl _
  | cons u d ih =>
    cases u
    change p3gSquareSum (p3gStreamCoeff (p3iMaskStreams c s)) (p3gTwice (n+TreeN.succ d)) + -p3gSquareSum (p3gStreamCoeff (p3iMaskStreams c s)) (p3gTwice n) ≤
      p3gSquareSum (p3gStreamCoeff c) (p3gTwice (n+TreeN.succ d)) + -p3gSquareSum (p3gStreamCoeff c) (p3gTwice n)
    rw [TreeN.add_succ,p3i_square_step,p3i_square_step]
    exact TreeR.add_le_add (TreeR.add_le_add (p3i_mask_square_le c s (TreeN.succ (p3gTwice (n+d)))) (p3i_mask_square_le c s (p3gTwice (n+d)))) ih

def p3iBlockMask (D : P3gBlockData) (s : TreeN → Bool) : P3gBlockData :=
  ⟨p3iMaskStreams D.streams s,D.modulus,fun k n m hn hm => TreeR.le_trans (p3i_mask_tail_le D.streams s n m hm) (D.tail k n m hn hm)⟩

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "Q" => p3dProjector o b (x::ρ)
local notation "e" => p3fUnitIncrement o b (x::ρ)

def p3iPairCoefficient (A : H) (i : TreeN) : TreeR QStar := omegaHaarCompletion_pair o (e i) (R A)

def p3iPairMask (s : TreeN → Bool) : H → H :=
  Quotient.lift (fun D => p3hPairClass o b x ρ (p3iBlockMask D s)) (by
    intro D F he
    apply Quotient.sound
    apply p3g_block_limit_congr o b x ρ
    intro i
    change p3gStreamCoeff (p3iMaskStreams D.streams s) i = p3gStreamCoeff (p3iMaskStreams F.streams s) i
    have hh := congrArg (omegaHaarCompletion_pair o (e i)) he
    change omegaHaarCompletion_pair o (e i) (p3gBlockLimit o b x ρ D) = omegaHaarCompletion_pair o (e i) (p3gBlockLimit o b x ρ F) at hh
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient] at hh
    rw [p3i_mask_coeff,p3i_mask_coeff,hh])

theorem p3i_pair_mask_coeff (s : TreeN → Bool) (A : H) (i : TreeN) :
    p3iPairCoefficient o b x ρ (p3iPairMask o b x ρ s A) i = if s i then p3iPairCoefficient o b x ρ A i else 𝟘 := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o (e i) (p3gBlockLimit o b x ρ (p3iBlockMask D s)) = if s i then omegaHaarCompletion_pair o (e i) (p3gBlockLimit o b x ρ D) else 𝟘
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient]
    exact p3i_mask_coeff D.streams s i

theorem p3i_pair_J_even (A : H) (n : TreeN) :
    p3iPairCoefficient o b x ρ (J A) (p3gTwice n) = -p3iPairCoefficient o b x ρ A (TreeN.succ (p3gTwice n)) := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o (e (p3gTwice n)) (p3gBlockLimit o b x ρ (p3gBlockJ D)) = -omegaHaarCompletion_pair o (e (TreeN.succ (p3gTwice n))) (p3gBlockLimit o b x ρ D)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient,p3g_stream_even,p3g_stream_odd] <;> rfl

theorem p3i_pair_J_odd (A : H) (n : TreeN) :
    p3iPairCoefficient o b x ρ (J A) (TreeN.succ (p3gTwice n)) = p3iPairCoefficient o b x ρ A (p3gTwice n) := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o (e (TreeN.succ (p3gTwice n))) (p3gBlockLimit o b x ρ (p3gBlockJ D)) = omegaHaarCompletion_pair o (e (p3gTwice n)) (p3gBlockLimit o b x ρ D)
    rw [p3g_block_limit_coefficient,p3g_block_limit_coefficient,p3g_stream_odd,p3g_stream_even] <;> rfl

theorem p3i_mask_commutes_J (s : TreeN → Bool) (hs : ∀ n, s (p3gTwice n) = s (TreeN.succ (p3gTwice n))) (A : H) :
    J (p3iPairMask o b x ρ s A) = p3iPairMask o b x ρ s (J A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · change p3iPairCoefficient o b x ρ (J (p3iPairMask o b x ρ s A)) (p3gTwice n) = p3iPairCoefficient o b x ρ (p3iPairMask o b x ρ s (J A)) (p3gTwice n)
    rw [p3i_pair_J_even,p3i_pair_mask_coeff,p3i_pair_mask_coeff,p3i_pair_J_even,hs]
    cases s (TreeN.succ (p3gTwice n)) with
    | false => exact neg_zero
    | true => rfl
  · change p3iPairCoefficient o b x ρ (J (p3iPairMask o b x ρ s A)) (TreeN.succ (p3gTwice n)) = p3iPairCoefficient o b x ρ (p3iPairMask o b x ρ s (J A)) (TreeN.succ (p3gTwice n))
    rw [p3i_pair_J_odd,p3i_pair_mask_coeff,p3i_pair_mask_coeff,p3i_pair_J_odd,hs]

def p3iCutMask (n : TreeN) (i : TreeN) : Bool := decide (TreeN.PathLT i n)

theorem p3i_stage_partial_mask (n m : TreeN) (D : P3gBlockData) : Q n (p3gBlockPartial o b (x::ρ) D m) = p3gBlockPartial o b (x::ρ) (p3iBlockMask D (p3iCutMask n)) m := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  change omegaHaarCompletion_pair o Z (omegaHaarCompletion_reminimize o (r249Deep o b (b+n) (x::ρ)) (p3gBlockPartial o b (x::ρ) D m)) = _
  rw [← omegaHaarCompletion_reminimize_selfAdjoint]
  unfold p3gBlockPartial p3gPartial
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_congr
  intro i hi
  rw [omegaHaarCompletion_reminimize_selfAdjoint]
  change p3gStreamCoeff D.streams i * omegaHaarCompletion_pair o Z (Q n (e i)) = p3gStreamCoeff (p3iMaskStreams D.streams (p3iCutMask n)) i * omegaHaarCompletion_pair o Z (e i)
  rw [p3i_mask_coeff]
  by_cases h : TreeN.PathLT i n
  · rw [p3f_unit_projector_fixed o b (x::ρ) n i h]
    unfold p3iCutMask
    rw [decide_eq_true h]; rfl
  · rw [p3f_unit_projector_killed o b (x::ρ) n i (TreeN.le_of_not_lt h),omegaHaarCompletion_pair_zero_right,mul_zero]
    unfold p3iCutMask
    rw [decide_eq_false h]
    exact (zero_mul _).symm

theorem p3i_stage_realizes_cut (n : TreeN) (A : H) : Q n (R A) = R (p3iPairMask o b x ρ (p3iCutMask n) A) := by
  induction A using Quotient.ind with
  | _ D =>
    change Q n (p3gBlockLimit o b x ρ D) = p3gBlockLimit o b x ρ (p3iBlockMask D (p3iCutMask n))
    have h := r73_reminimize_strongContinuous o (r249Deep o b (b+n) (x::ρ)) _ _ (p3g_block_limit_converges o b x ρ D)
    change OmegaHaarCompletionConverges o (fun m => Q n (p3gBlockPartial o b (x::ρ) D m)) (Q n (p3gBlockLimit o b x ρ D)) at h
    rw [show (fun m => Q n (p3gBlockPartial o b (x::ρ) D m)) = p3gBlockPartial o b (x::ρ) (p3iBlockMask D (p3iCutMask n)) from funext (fun m => p3i_stage_partial_mask o b x ρ n m D)] at h
    exact omegaHaarCompletion_limit_unique o _ _ _ h (p3g_block_limit_converges o b x ρ _)

end

theorem p3i_even_odd_same_cut (k n : TreeN) : TreeN.PathLT (p3gTwice k) (p3gTwice n) ↔ TreeN.PathLT (TreeN.succ (p3gTwice k)) (p3gTwice n) := by
  constructor
  · intro h
    by_cases hk : TreeN.PathLT k n
    · have h' := p3g_twice_mono (TreeN.succ k) n (TreeN.succ_le_of_lt hk)
      exact TreeN.lt_of_lt_of_le (TreeN.lt_succ_self (TreeN.succ (p3gTwice k))) h'
    · exact False.elim ((TreeN.not_lt_of_le (p3g_twice_mono n k (TreeN.le_of_not_lt hk))) h)
  · intro h
    exact TreeN.lt_trans (TreeN.lt_succ_self _) h

theorem p3i_even_cut_mask (n k : TreeN) : p3iCutMask (p3gTwice n) (p3gTwice k) = p3iCutMask (p3gTwice n) (TreeN.succ (p3gTwice k)) := by
  unfold p3iCutMask
  by_cases h : TreeN.PathLT (p3gTwice k) (p3gTwice n)
  · rw [decide_eq_true h,decide_eq_true ((p3i_even_odd_same_cut k n).1 h)]
  · rw [decide_eq_false h,decide_eq_false (fun h' => h ((p3i_even_odd_same_cut k n).2 h'))]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3iAddressIndex
#print axioms LocalStar.Rootless.p3i_address_reconstruct
#print axioms LocalStar.Rootless.p3i_index_cases
#print axioms LocalStar.Rootless.p3iSelectName
#print axioms LocalStar.Rootless.p3iMaskStreams
#print axioms LocalStar.Rootless.p3i_mask_coeff
#print axioms LocalStar.Rootless.p3i_mask_square_le
#print axioms LocalStar.Rootless.p3i_mask_tail_le
#print axioms LocalStar.Rootless.p3iBlockMask
#print axioms LocalStar.Rootless.p3iPairCoefficient
#print axioms LocalStar.Rootless.p3iPairMask
#print axioms LocalStar.Rootless.p3i_pair_mask_coeff
#print axioms LocalStar.Rootless.p3i_pair_J_even
#print axioms LocalStar.Rootless.p3i_pair_J_odd
#print axioms LocalStar.Rootless.p3i_mask_commutes_J
#print axioms LocalStar.Rootless.p3iCutMask
#print axioms LocalStar.Rootless.p3i_stage_partial_mask
#print axioms LocalStar.Rootless.p3i_stage_realizes_cut
#print axioms LocalStar.Rootless.p3i_even_odd_same_cut
#print axioms LocalStar.Rootless.p3i_even_cut_mask
