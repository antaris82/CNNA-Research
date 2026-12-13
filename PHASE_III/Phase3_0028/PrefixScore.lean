import Phase3_0027.WindowScore

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "ev" => p3gTwice
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n4" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
local notation "T" => p3zConjugatedJ o b x ρ n1 n2
local notation "W" => p3sScore o b x ρ
local notation "t" => p3pTransfer o b x ρ
local notation "q" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "S" => SComplex.sumRL
local notation "P" => p3gPrefix

theorem p3ab_quaternion_outside_read (a d : TreeR QStar) (A : V) (k : TreeN) (hk : TreeN.PathLE n4 k) :
    c (T a d A) k = c (J A) k := by
  rcases p3i_index_cases k with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · have h0 : n ≠ n0 := by
      intro h; subst n
      exact TreeN.not_lt_of_le hk (by decide)
    have h1 : n ≠ n1 := by
      intro h; subst n
      exact TreeN.not_lt_of_le hk (by decide)
    exact (p3z_quaternion_tail o b x ρ n h0 h1 a d A).1
  · have h0 : n ≠ n0 := by
      intro h; subst n
      exact TreeN.not_lt_of_le hk (by decide)
    have h1 : n ≠ n1 := by
      intro h; subst n
      exact TreeN.not_lt_of_le hk (by decide)
    exact (p3z_quaternion_tail o b x ρ n h0 h1 a d A).2

theorem p3ab_quaternion_outside_transfer (a d : TreeR QStar) (i j : TreeN) (h : TreeN.PathLE n4 i) :
    t (T a d) i j = t J i j := by
  rw [p3p_transfer_symm o b x ρ (T a d) (p3z_conjugated_skew o b x ρ n1 n2 a d) i j,
    p3p_transfer_symm o b x ρ J (p3h_pair_J_skew o b x ρ) i j]
  unfold p3pTransfer
  rw [p3ab_quaternion_outside_read o b x ρ a d (u j) i h]

theorem p3ab_score_tail_step (a d : TreeR QStar) (n : TreeN) (hn : TreeN.PathLE n4 n) :
    W J (TreeN.succ n)+ -(W (T a d) (TreeN.succ n)) = W J n+ -(W (T a d) n) := by
  rw [p3s_score_step o b x ρ J (p3h_pair_J_skew o b x ρ) n,
    p3s_score_step o b x ρ (T a d) (p3z_conjugated_skew o b x ρ n1 n2 a d) n]
  have he : S (P n) (fun j => (q n*q j)*t (T a d) n j) = S (P n) (fun j => (q n*q j)*t J n j) := by
    apply SComplex.sumRL_congr
    intro j _
    rw [p3ab_quaternion_outside_transfer o b x ρ a d n j hn]
  simp only [he]
  generalize S (P n) (fun j => (q n*q j)*t J n j) = z
  rw [neg_add,add_add_add_comm,add_neg_cancel,add_zero]

theorem p3ab_prefix_score_loss_constant (a d : TreeR QStar) (n : TreeN) (hn : TreeN.PathLE n4 n) :
    W J n+ -(W (T a d) n) = W J n4+ -(W (T a d) n4) := by
  induction n with
  | nil => exact False.elim (TreeN.not_lt_of_le hn (by decide))
  | cons k n ih =>
    cases k
    change TreeN.PathLE n4 (TreeN.succ n) at hn
    change W J (TreeN.succ n)+ -(W (T a d) (TreeN.succ n)) = _
    by_cases h : TreeN.PathLE n4 n
    · rw [p3ab_score_tail_step o b x ρ a d n h]
      exact ih h
    · have h' : TreeN.PathLT n n4 := by
        rcases TreeN.le_or_lt n4 n with h0 | h0
        · exact False.elim (h h0)
        · exact h0
      rw [← TreeN.le_antisymm hn (TreeN.succ_le_of_lt h')]

theorem p3ab_prefix_score_loss (a d : TreeR QStar) (hc : a*a+d*d = 𝟙) (n : TreeN) (hn : TreeN.PathLE n4 n) :
    W J n+ -(W (T a d) n) = (d*d)*((q n0+ -(q (TreeN.succ n2)))*(q n1+ -(q n2)))+
      (d*d)*((q n0+ -(q (TreeN.succ n2)))*(q n1+ -(q n2))) := by
  rw [p3ab_prefix_score_loss_constant o b x ρ a d n hn,p3aa_window_score_loss o b x ρ a d hc]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ab_quaternion_outside_read
#print axioms LocalStar.Rootless.p3ab_quaternion_outside_transfer
#print axioms LocalStar.Rootless.p3ab_score_tail_step
#print axioms LocalStar.Rootless.p3ab_prefix_score_loss_constant
#print axioms LocalStar.Rootless.p3ab_prefix_score_loss
