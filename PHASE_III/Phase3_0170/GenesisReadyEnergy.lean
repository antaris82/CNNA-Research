import Phase3_0113.FixedArityWords
import Phase3_0169.GenesisDetectorBudget
import Phase3_0160.GenesisRecordFeedback

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "T" => ffAutoDualRepeat
local notation "M" => ffAutoDualMark

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem ff_ready_word_dark_energy (o : N) (p : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (r x : H o)
    (hd : P o p (r181ResponseEval o (p3dkPrimitiveWordExpr w) r) = Z o) :
    let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
    B o (P o p (U (A o r x))) (P o p (U (A o r x))) =
      B o (P o p (U x)) (P o p (U x)) ∧
    B o (P o p (U (A o r x))) (P o p (U (A o r x))) ≤ B o x x := by
  dsimp only
  rw [r181ResponseEval_add,omegaHaarCompletion_reminimize_add,hd,
    omegaHaarCompletion_zero_add]
  refine ⟨rfl,?_⟩
  let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
  change B o (P o p (U x)) (P o p (U x)) ≤ B o x x
  have hc := omegaHaarCompletion_reminimize_energy_le o p (U x)
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    p3dk_primitive_word_pair o w] at hc
  exact hc

theorem ff_ready_word_dark_scaled (o : N) (p : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (r x : H o) (t : R)
    (hd : P o p (r181ResponseEval o (p3dkPrimitiveWordExpr w) r) = Z o) :
    let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
    B o (P o p (U (A o r (S o t x)))) (P o p (U (A o r (S o t x)))) ≤
      t * (t * B o x x) := by
  have h := (ff_ready_word_dark_energy o p w r (S o t x) hd).2
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right] at h
  exact h

theorem ff_ready_word_regional_change (o : N) (p : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (r x : H o) :
    let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
    let d := omegaHaarCompletion_difference o (P o p (U (A o r x))) (P o p (U r))
    B o d d = B o (P o p (U x)) (P o p (U x)) ∧ B o d d ≤ B o x x := by
  dsimp only
  rw [r181ResponseEval_add,omegaHaarCompletion_reminimize_add]
  let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
  let a := P o p (U r)
  let b := P o p (U x)
  change B o (omegaHaarCompletion_difference o (A o a b) a)
      (omegaHaarCompletion_difference o (A o a b) a) = B o b b ∧
    B o (omegaHaarCompletion_difference o (A o a b) a)
      (omegaHaarCompletion_difference o (A o a b) a) ≤ B o x x
  have he : omegaHaarCompletion_difference o (A o a b) a = b := by
    unfold omegaHaarCompletion_difference
    rw [omegaHaarCompletion_add_comm o a b,omegaHaarCompletion_add_assoc,
      omegaHaarCompletion_add_neg_cancel,omegaHaarCompletion_add_zero]
  rw [he]
  refine ⟨rfl,?_⟩
  have hc := omegaHaarCompletion_reminimize_energy_le o p (U x)
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    p3dk_primitive_word_pair o w] at hc
  exact hc

private theorem ffReadyRepeatPair (z : TreeZ) (n : TreeN) (u v : H (O z)) :
    B (O z) (T z n u) (T z n v) = B (O z) u v := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    change B (O z) (ffAutoDual z (T z n u)) (ffAutoDual z (T z n v)) = _
    rw [ff_aut_dual_pair,ih]

theorem ff_ready_bank_transport_unchanged (z : TreeZ) (b : Bool) (k n : TreeN)
    (c : R) (x : H (O z)) (hx : B (O z) (M z b k) x = 𝟘) :
    B (O z) (T z n (M z b k)) (T z n (ffGenesisAddStored z x b k c)) =
      c * B (O z) (M z b k) (M z b k) := by
  rw [ffReadyRepeatPair,ffGenesisAddStored,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,hx,zero_add]

theorem ff_ready_actual_bank_not_reservoir (z : TreeZ) (a b : Bool) (k n : TreeN)
    (c : R) (i : ffHistorySlot) :
    let x := ffJointRow z (a,TreeN.zero)
    let v := ffGenesisAddStored z x b k c
    B (O z) (T z n (M z b k)) (T z n v) =
      c * B (O z) (M z b k) (M z b k) ∧
    B (O z) (M z i.1 TreeN.zero) (T z (TreeN.succ i.2) v) =
      B (O z) (M z i.1 TreeN.zero) (T z (TreeN.succ i.2) x) := by
  dsimp only
  refine ⟨ff_ready_bank_transport_unchanged z b k n c _ ?_,?_⟩
  · rw [omegaHaarCompletion_pair_comm]
    exact (ff_detector_first_rows_dark z a).2 b k
  · exact ff_genesis_stored_no_future_feedback z _ b k c i

theorem ff_ready_actual_first_scaled (z : TreeZ) (a b d : Bool) (k : TreeN)
    (c t : R) :
    ffFirstEntry z d (ffGenesisAddStored z (S (O z) t (ffJointRow z (a,TreeN.zero))) b k c) =
      t * (if d = a then ffDarkRate else 𝟘) := by
  let x := ffJointRow z (a,TreeN.zero)
  have he := ff_genesis_stored_no_future_feedback z (S (O z) t x) b k c
    (d,TreeN.zero)
  change ffFirstEntry z d (ffGenesisAddStored z (S (O z) t x) b k c) =
    ffFirstEntry z d (S (O z) t x) at he
  rw [he]
  have hs : ffFirstEntry z d (S (O z) t x) = t * ffFirstEntry z d x := by
    unfold ffFirstEntry
    rw [← ff_aut_dual_back_adj,omegaHaarCompletion_pair_scale_right,ff_aut_dual_back_adj]
  rw [hs]
  unfold x
  rw [ff_detector_first_rows_read]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ready_word_dark_energy
#print axioms LocalStar.Rootless.ff_ready_word_dark_scaled
#print axioms LocalStar.Rootless.ff_ready_bank_transport_unchanged
#print axioms LocalStar.Rootless.ff_ready_actual_bank_not_reservoir
#print axioms LocalStar.Rootless.ff_ready_word_regional_change
#print axioms LocalStar.Rootless.ff_ready_actual_first_scaled
