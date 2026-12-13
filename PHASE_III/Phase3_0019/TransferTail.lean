import Phase3_0018.OddBoundClosure
import Phase3_0003.LimitGeometry
import Phase3_0016.TransferLoss
import Rootless_Global.G426TrackedCylinderTrace
import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => SComplex.sumRL
local notation "P" => p3gPrefix

theorem p3s_weighted_step (I : List TreeN) (a : TreeN) (d : TreeN → TreeR QStar)
    (t : TreeN → TreeN → TreeR QStar) (hs : ∀ i j, t i j = t j i) (hz : t a a = 𝟘) :
    p3pWeightedScore (a::I) d t = p3pWeightedScore I d t +
      (S I (fun j => (d a*d j)*t a j) + S I (fun j => (d a*d j)*t a j)) := by
  unfold p3pWeightedScore p3pDoubleSum
  change ((d a*d a)*t a a + S I (fun j => (d a*d j)*t a j)) +
    S I (fun i => (d i*d a)*t i a + S I (fun j => (d i*d j)*t i j)) = _
  rw [hz,mul_zero,zero_add,SComplex.sumRL_add]
  have he : S I (fun i => (d i*d a)*t i a) = S I (fun i => (d a*d i)*t a i) := by
    apply SComplex.sumRL_congr
    intro i hi
    rw [mul_comm (d i) (d a),hs i a]
  rw [he,← add_assoc,add_comm (S I (fun j => (d a*d j)*t a j) + S I (fun j => (d a*d j)*t a j))]

theorem p3s_row_bound (I : List TreeN) (a : TreeN) (d : TreeN → TreeR QStar)
    (t : TreeN → TreeN → TreeR QStar) (D : TreeR QStar) (ha : 𝟘 ≤ d a) (hD : 𝟘 ≤ D)
    (hd : ∀ j, InL j I → d j ≤ D) (ht : ∀ j, InL j I → 𝟘 ≤ t a j) (hb : S I (t a) ≤ 𝟙) :
    S I (fun j => (d a*d j)*t a j) ≤ d a*D := by
  have h : S I (fun j => (d a*d j)*t a j) ≤ S I (fun j => (d a*D)*t a j) := by
    apply SComplex.sumRL_le
    intro j hj
    rw [mul_comm (d a*d j),mul_comm (d a*D)]
    exact TreeR.mul_le_mul_of_nonneg_left (ht j hj) (TreeR.mul_le_mul_of_nonneg_left ha (hd j hj))
  rw [SComplex.sumRL_mul_left] at h
  have hp := TreeR.mul_le_mul_of_nonneg_left ha hD
  rw [mul_zero] at hp
  have h' := TreeR.mul_le_mul_of_nonneg_left hp hb
  rw [mul_one] at h'
  exact TreeR.le_trans h h'

theorem p3s_telescoping_bound (f B : TreeN → TreeR QStar) (C : TreeR QStar)
    (hn : ∀ n, 𝟘 ≤ B n) (hC : 𝟘 ≤ C)
    (hs : ∀ n, f n ≤ f (TreeN.succ n))
    (hb : ∀ n, f (TreeN.succ n) + C*B (TreeN.succ n) ≤ f n + C*B n)
    (n m : TreeN) (h : TreeN.PathLE n m) : f n ≤ f m ∧ f m ≤ f n + C*B n := by
  obtain ⟨k,rfl⟩ := TreeN.exists_of_le h
  have haux : ∀ k : TreeN, f n ≤ f (n+k) ∧ f (n+k)+C*B (n+k) ≤ f n+C*B n := by
    intro k
    induction k with
    | nil => rw [show (([] : TreeN)) = TreeN.zero from rfl,TreeN.add_zero]; exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons u k ih =>
      cases u
      change f n ≤ f (n+TreeN.succ k) ∧ f (n+TreeN.succ k)+C*B (n+TreeN.succ k) ≤ f n+C*B n
      rw [TreeN.add_succ]
      exact ⟨TreeR.le_trans ih.1 (hs _),TreeR.le_trans (hb _) ih.2⟩
  have hk := haux k
  have hp := TreeR.mul_le_mul_of_nonneg_left hC (hn (n+k))
  rw [mul_zero] at hp
  have h' := TreeR.add_le_add_left (f (n+k)) hp
  rw [add_zero] at h'
  exact ⟨hk.1,TreeR.le_trans h' hk.2⟩

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "d" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "B" => (fun i => TreeR.ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+i)))
local notation "t" => p3pTransfer o b x ρ

def p3sScore (T : V → V) (n : TreeN) : TreeR QStar := p3oPairWeightedScore o b x ρ (P n) T

include o in
theorem p3s_weight_tail_step (n : TreeN) : TreeR.ofQ (p3fIncrementQ b (x::ρ) n) = B n + -B (TreeN.succ n) := by
  have h := p3c_increment_tail_difference o b (b+n) (b+TreeN.succ n) (x::ρ) (TreeN.le_add b n)
    (TreeN.add_le_add_left b (TreeN.le_succ n))
  change omegaHaarCompletion_energy o (p3bPathIncrement o b (x::ρ) n) = _ at h
  rw [← omegaHaarCompletion_pair_self,p3f_increment_pair_rational] at h
  exact h

include o in
theorem p3s_tail_nonneg (n : TreeN) : (𝟘 : TreeR QStar) ≤ B n := by
  dsimp only; rw [← p3c_arity_limit_exact_tail o b (x::ρ) n]
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self]
  exact omegaHaarCompletion_pair_nonneg o _

theorem p3s_weight_nonneg (i : TreeN) : (𝟘 : TreeR QStar) ≤ d i := by
  rw [← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (p3f_incrementQ_pos b x ρ i))

theorem p3s_weight_le_first (i : TreeN) : d i ≤ d TreeN.zero := by
  rcases TreeN.lt_or_eq_or_gt TreeN.zero i with h | h | h
  · exact TreeR.le_of_lt (p3n_increment_decreases b x ρ _ _ h)
  · rw [← h]; exact TreeR.le_refl _
  · exact False.elim (TreeN.not_lt_zero _ h)

theorem p3s_score_step (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y)) (n : TreeN) :
    p3sScore o b x ρ T (TreeN.succ n) = p3sScore o b x ρ T n +
      (S (P n) (fun j => (d n*d j)*t T n j) + S (P n) (fun j => (d n*d j)*t T n j)) := by
  unfold p3sScore
  rw [← p3p_actual_weighted_score o b x ρ (P (TreeN.succ n)) T,← p3p_actual_weighted_score o b x ρ (P n) T]
  exact p3s_weighted_step (P n) n d (t T) (p3p_transfer_symm o b x ρ T hs) (p3p_transfer_diagonal o b x ρ T hs n)

theorem p3s_score_step_mono (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y)) (n : TreeN) :
    p3sScore o b x ρ T n ≤ p3sScore o b x ρ T (TreeN.succ n) := by
  rw [p3s_score_step o b x ρ T hs n]
  have h : 𝟘 ≤ S (P n) (fun j => (d n*d j)*t T n j) := by
    apply SComplex.sumRL_nonneg
    intro j hj
    have h1 := TreeR.mul_le_mul_of_nonneg_left (p3s_weight_nonneg b x ρ n) (p3s_weight_nonneg b x ρ j)
    rw [mul_zero] at h1
    have h2 := TreeR.mul_le_mul_of_nonneg_left h1 (p3p_transfer_nonneg o b x ρ T n j)
    rw [mul_zero] at h2
    exact h2
  have he := TreeR.add_le_add h h
  rw [zero_add] at he
  have h' := TreeR.add_le_add_left (p3sScore o b x ρ T n) he
  rw [add_zero] at h'
  exact h'

theorem p3s_score_step_tail (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (n : TreeN) :
    p3sScore o b x ρ T (TreeN.succ n) + (d TreeN.zero+d TreeN.zero)*B (TreeN.succ n) ≤
      p3sScore o b x ρ T n + (d TreeN.zero+d TreeN.zero)*B n := by
  let C := d TreeN.zero+d TreeN.zero
  let R := S (P n) (fun j => (d n*d j)*t T n j)
  have h := p3s_row_bound (P n) n d (t T) (d TreeN.zero) (p3s_weight_nonneg b x ρ n)
    (p3s_weight_nonneg b x ρ TreeN.zero) (fun j _ => p3s_weight_le_first b x ρ j)
    (fun j _ => p3p_transfer_nonneg o b x ρ T n j) (p3p_transfer_column_bound o b x ρ T hi _ (p3g_prefix_nodup n) n)
  have hh : R+R ≤ C*d n := by
    unfold C R
    rw [right_distrib,mul_comm (d TreeN.zero) (d n)]
    exact TreeR.add_le_add h h
  have he : d n+B (TreeN.succ n) = B n := by
    dsimp only; rw [p3s_weight_tail_step o b x ρ n,add_assoc,neg_add_cancel,add_zero]
  rw [p3s_score_step o b x ρ T hs n,add_assoc]
  change p3sScore o b x ρ T n+(R+R+C*B (TreeN.succ n)) ≤ p3sScore o b x ρ T n+C*B n
  apply TreeR.add_le_add_left
  have h' := TreeR.add_le_add_right (C*B (TreeN.succ n)) hh
  rw [← left_distrib,he] at h'
  exact h'

theorem p3s_score_tail (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (n m : TreeN) (h : TreeN.PathLE n m) :
    p3sScore o b x ρ T n ≤ p3sScore o b x ρ T m ∧ p3sScore o b x ρ T m ≤
      p3sScore o b x ρ T n+(d TreeN.zero+d TreeN.zero)*B n := by
  apply p3s_telescoping_bound _ B _ (p3s_tail_nonneg o b x ρ)
  · have hh := TreeR.add_le_add (p3s_weight_nonneg b x ρ TreeN.zero) (p3s_weight_nonneg b x ρ TreeN.zero)
    rw [zero_add] at hh
    exact hh
  · exact p3s_score_step_mono o b x ρ T hs
  · exact p3s_score_step_tail o b x ρ T hs hi
  · exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3s_weighted_step
#print axioms LocalStar.Rootless.p3s_row_bound
#print axioms LocalStar.Rootless.p3s_telescoping_bound
#print axioms LocalStar.Rootless.p3sScore
#print axioms LocalStar.Rootless.p3s_weight_tail_step
#print axioms LocalStar.Rootless.p3s_tail_nonneg
#print axioms LocalStar.Rootless.p3s_weight_nonneg
#print axioms LocalStar.Rootless.p3s_weight_le_first
#print axioms LocalStar.Rootless.p3s_score_step
#print axioms LocalStar.Rootless.p3s_score_step_mono
#print axioms LocalStar.Rootless.p3s_score_step_tail
#print axioms LocalStar.Rootless.p3s_score_tail
