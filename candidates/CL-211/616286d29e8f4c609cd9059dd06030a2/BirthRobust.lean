import FirstBirth
import Phase3_0059.ShiftDefect

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.FirstBirth
open Energy FTree Ground

variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "T" => p3bhPairShift o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun k => TreeN.succ (p3gTwice k))
local notation "R" => p3hPairRealize o b x ρ
local notation "B" => omegaHaarCompletion_pair o
local notation "F" => TreeR QStar

def columnError (A C : V) : F :=
  let D := omegaHaarCompletion_difference o (R A) (R C)
  B D D

theorem column_error_expand (A C : V) :
    columnError o b x ρ A C = (E A A + -E C A) + (-E C A + E C C) := by
  unfold columnError p3hPairE
  rw [omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_comm o (R A) (R C),neg_add,neg_neg]

theorem column_error_bound (A C : V) (δ : F)
    (ha : E A A ≤ 𝟙) (hc : E C C = 𝟙) (hr : 𝟙 + -δ ≤ E C A) :
    columnError o b x ρ A C ≤ δ+δ := by
  rw [column_error_expand, hc]
  have hn := TreeR.neg_le_neg hr
  have hh := TreeR.add_le_add (TreeR.add_le_add ha hn)
    (TreeR.add_le_add_right (𝟙 : F) hn)
  have hl : (𝟙 : F) + -(𝟙 + -δ) = δ := by
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  have hrw : -(𝟙 + -δ) + (𝟙 : F) = δ := (add_comm _ _).trans hl
  rw [hl,hrw] at hh
  exact hh

theorem read_error_columns (S : V → V)
    (hsk : ∀ X Y, E (S X) Y = -E X (S Y))
    (hco : ∀ X, E (S X) (S X) ≤ E X X)
    (n : TreeN) (δ : F) (hr : 𝟙 + -δ ≤ c (S (u (ev n))) (od n)) :
    columnError o b x ρ (S (u (ev n))) (J (u (ev n))) ≤ δ+δ ∧
    columnError o b x ρ (S (u (od n))) (J (u (od n))) ≤ δ+δ := by
  have he (i : TreeN) : E (S (u i)) (S (u i)) ≤ 𝟙 := by
    have h := hco (u i)
    rw [p3i_pair_unit_energy] at h
    exact h
  have hj (i : TreeN) : E (J (u i)) (J (u i)) = 𝟙 := by
    rw [p3h_pair_J_isometry,p3i_pair_unit_energy]
  refine ⟨column_error_bound o b x ρ _ _ δ (he _) (hj _) ?_,
    column_error_bound o b x ρ _ _ δ (he _) (hj _) ?_⟩
  · rw [p3i_pair_unit_J_odd,← p3m_coeff_pair]
    exact hr
  · rw [p3m_unit_J_reverse]
    change 𝟙 + -δ ≤ B (R (p3hPairNeg o b x ρ (u (ev n)))) (R (S (u (od n))))
    rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_neg_left]
    change 𝟙 + -δ ≤ -E (u (ev n)) (S (u (od n)))
    rw [← p3m_coeff_pair,p3n_skew_coeff o b x ρ S hsk (od n) (ev n),neg_neg]
    exact hr

theorem stationary_error_columns (S : V → V)
    (hsk : ∀ X Y, E (S X) Y = -E X (S Y))
    (hco : ∀ X, E (S X) (S X) ≤ E X X)
    (hs : ∀ X Y, E (T X) (S (T Y)) = E X (S Y))
    (δ : F) (hf : 𝟙 + -δ ≤ c (S (u TreeN.zero)) TreeN.one) (n : TreeN) :
    columnError o b x ρ (S (u (ev n))) (J (u (ev n))) ≤ δ+δ ∧
    columnError o b x ρ (S (u (od n))) (J (u (od n))) ≤ δ+δ := by
  apply read_error_columns o b x ρ S hsk hco n δ
  rw [shift_stationary_read o b x ρ S hs n]
  exact hf

def readSlack (δ : F) (ε : TreeN → F) : TreeN → F
    | [] => δ
    | _ :: n => readSlack δ ε n + ε n

theorem drifting_read_bound (S : V → V) (δ : F) (ε : TreeN → F)
    (hf : 𝟙 + -δ ≤ c (S (u TreeN.zero)) TreeN.one)
    (hs : ∀ n, c (S (u (ev n))) (od n) + -ε n ≤
      c (S (u (ev (TreeN.succ n)))) (od (TreeN.succ n)))
    (n : TreeN) : 𝟙 + -(readSlack δ ε n) ≤ c (S (u (ev n))) (od n) := by
  induction n with
  | nil => exact hf
  | cons l n ih =>
    cases l
    change 𝟙 + -(readSlack δ ε n + ε n) ≤
      c (S (u (ev (TreeN.succ n)))) (od (TreeN.succ n))
    rw [neg_add,← add_assoc]
    exact TreeR.le_trans (TreeR.add_le_add_right (-ε n) ih) (hs n)

theorem drifting_error_columns (S : V → V)
    (hsk : ∀ X Y, E (S X) Y = -E X (S Y))
    (hco : ∀ X, E (S X) (S X) ≤ E X X)
    (δ : F) (ε : TreeN → F)
    (hf : 𝟙 + -δ ≤ c (S (u TreeN.zero)) TreeN.one)
    (hs : ∀ n, c (S (u (ev n))) (od n) + -ε n ≤
      c (S (u (ev (TreeN.succ n)))) (od (TreeN.succ n)))
    (n : TreeN) :
    columnError o b x ρ (S (u (ev n))) (J (u (ev n))) ≤
      readSlack δ ε n+readSlack δ ε n ∧
    columnError o b x ρ (S (u (od n))) (J (u (od n))) ≤
      readSlack δ ε n+readSlack δ ε n :=
  read_error_columns o b x ρ S hsk hco n (readSlack δ ε n)
    (drifting_read_bound o b x ρ S δ ε hf hs n)

def reverseJ (A : V) : V := p3hPairNeg o b x ρ (J A)

theorem reverse_j_skew (X Y : V) :
    E (reverseJ o b x ρ X) Y = -E X (reverseJ o b x ρ Y) := by
  unfold reverseJ p3hPairE
  rw [p3h_pair_realize_neg,p3h_pair_realize_neg,
    omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]
  exact congrArg (fun a : F => -a) (p3h_pair_J_skew o b x ρ X Y) |>.trans (neg_neg _)

theorem reverse_j_energy (X : V) :
    E (reverseJ o b x ρ X) (reverseJ o b x ρ X) = E X X := by
  unfold reverseJ p3hPairE
  rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_neg_left,
    omegaHaarCompletion_pair_neg_right,neg_neg]
  exact p3h_pair_J_isometry o b x ρ X X

theorem reverse_j_stationary (X Y : V) :
    E (T X) (reverseJ o b x ρ (T Y)) = E X (reverseJ o b x ρ Y) := by
  unfold reverseJ p3hPairE
  rw [p3h_pair_realize_neg,p3h_pair_realize_neg,
      omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
      ← p3bi_shift_J, p3bh_shift_pair]

theorem reverse_j_seed :
    c (reverseJ o b x ρ (u TreeN.zero)) TreeN.one = -𝟙 := by
  unfold reverseJ
  rw [p3i_coeff_neg]
  change -c (J (u (ev TreeN.zero))) (od TreeN.zero) = -𝟙
  rw [p3i_pair_unit_J_odd,p3k_unit_coefficient_self]


theorem one_increment_not_commuting (U : V → V)
    (hu : ∀ i, U (u i) = u (TreeN.succ i)) :
    ¬ (∀ A, U (J A) = J (U A)) := by
  intro hs
  have h0 : J (u TreeN.zero) = u TreeN.one :=
    p3i_pair_unit_J_odd o b x ρ TreeN.zero
  have h1 : J (u TreeN.one) = p3hPairNeg o b x ρ (u TreeN.zero) :=
    p3m_unit_J_reverse o b x ρ TreeN.zero
  have h := hs (u TreeN.zero)
  rw [h0,hu TreeN.one,hu TreeN.zero] at h
  change u (TreeN.succ TreeN.one) = J (u TreeN.one) at h
  rw [h1] at h
  have hc := congrArg (fun A => c A TreeN.zero) h
  rw [p3i_coeff_neg,p3k_unit_coefficient_self] at hc
  have hz : c (u (TreeN.succ TreeN.one)) TreeN.zero = 𝟘 := by
    unfold p3iPairCoefficient
    rw [p3i_pair_unit_realize]
    exact p3f_unit_increment_pair_zero o b (x::ρ) _ _
      (TreeN.zero_lt_succ _)
  rw [hz] at hc
  have hq := congrArg (fun a : F => -a) hc
  rw [neg_zero,neg_neg] at hq
  have hlt : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
  rw [← hq] at hlt
  exact TreeR.lt_irrefl _ hlt


end LocalStar.Rootless.FirstBirth
