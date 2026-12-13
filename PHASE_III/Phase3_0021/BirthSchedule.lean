import Phase3_0015.DirectedNormalization
import Phase3_0012.ComponentExtension
import Phase3_0020.DirectedContraction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3uBirthSchedule : TreeN → List (TreeN × TreeN) × Option TreeN
  | [] => ([],none)
  | _::n =>
    match p3uBirthSchedule n with
    | (L,none) => (L,some n)
    | (L,some i) => ((i,n)::L,none)

def p3uCompletedPairs : TreeN → List (TreeN × TreeN)
  | [] => []
  | _::n => (p3gTwice n,TreeN.succ (p3gTwice n))::p3uCompletedPairs n

theorem p3u_schedule_even (n : TreeN) : p3uBirthSchedule (p3gTwice n) = (p3uCompletedPairs n,none) := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    change p3uBirthSchedule (TreeN.succ (TreeN.succ (p3gTwice n))) =
      ((p3gTwice n,TreeN.succ (p3gTwice n))::p3uCompletedPairs n,none)
    have h : p3uBirthSchedule (TreeN.succ (p3gTwice n)) = (p3uCompletedPairs n,some (p3gTwice n)) := by
      rw [p3uBirthSchedule.eq_def]; dsimp only [TreeN.succ,UnaryPath.extend]; rw [ih]
    rw [p3uBirthSchedule.eq_def]; dsimp only [TreeN.succ,UnaryPath.extend] at h ⊢; rw [h]

theorem p3u_schedule_odd (n : TreeN) : p3uBirthSchedule (TreeN.succ (p3gTwice n)) = (p3uCompletedPairs n,some (p3gTwice n)) := by
  rw [p3uBirthSchedule.eq_def]; dsimp only [TreeN.succ,UnaryPath.extend]; rw [p3u_schedule_even]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "eval" => r181ResponseEval o
local notation "J" => p3hPairJ o b x ρ
local notation "addH" => omegaHaarCompletion_add o
local notation "S" => omegaHaarCompletion_scale o
local notation "E" => omegaHaarCompletion_pair o
local notation "G" => p3kGlobalRowExpr o b x ρ

def p3uPairListExpr : List (TreeN × TreeN) → R181ResponseExpr
  | [] => .scale 𝟘 .unit
  | (i,j)::L => .sum (p3oNormalizedDirectedExpr o b x ρ i j) (p3uPairListExpr L)

def p3uBirthExpr (n : TreeN) : R181ResponseExpr := p3uPairListExpr o b x ρ (p3uBirthSchedule n).1

theorem p3u_row_pair_eval (n : TreeN) (X : H) :
    eval (p3oNormalizedDirectedExpr o b x ρ (p3gTwice n) (TreeN.succ (p3gTwice n))) X =
      addH (eval (G (TreeN.succ (p3gTwice n))) X) (eval (G (p3gTwice n)) X) := by
  unfold p3kGlobalRowExpr
  rw [p3g_address_odd,p3g_address_even]
  change eval (p3oNormalizedDirectedExpr o b x ρ (p3gTwice n) (TreeN.succ (p3gTwice n))) X =
    addH (eval (p3kGlobalMatrixExpr o b x ρ (TreeN.succ (p3gTwice n)) (p3gTwice n)) X)
      (S (-𝟙) (eval (p3kGlobalMatrixExpr o b x ρ (p3gTwice n) (TreeN.succ (p3gTwice n))) X))
  rw [p3o_eval_normalized_directed,p3k_eval_global_matrix,p3k_eval_global_matrix]
  unfold r187OuterSkew omegaHaarCompletion_difference
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem p3u_pairs_eval (n : TreeN) (X : H) :
    eval (p3uPairListExpr o b x ρ (p3uCompletedPairs n)) X = eval (p3kGlobalJExpr o b x ρ n) X := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    change addH (eval (p3oNormalizedDirectedExpr o b x ρ (p3gTwice n) (TreeN.succ (p3gTwice n))) X)
      (eval (p3uPairListExpr o b x ρ (p3uCompletedPairs n)) X) =
      addH (eval (G (TreeN.succ (p3gTwice n))) X)
        (addH (eval (G (p3gTwice n)) X) (eval (p3kGlobalJExpr o b x ρ n) X))
    rw [p3u_row_pair_eval,ih,omegaHaarCompletion_add_assoc]

theorem p3u_birth_even (n : TreeN) (X : H) :
    eval (p3uBirthExpr o b x ρ (p3gTwice n)) X = eval (p3kGlobalJExpr o b x ρ n) X := by
  unfold p3uBirthExpr
  rw [p3u_schedule_even]
  exact p3u_pairs_eval o b x ρ n X

theorem p3u_birth_odd (n : TreeN) (X : H) :
    eval (p3uBirthExpr o b x ρ (TreeN.succ (p3gTwice n))) X = eval (p3kGlobalJExpr o b x ρ n) X := by
  unfold p3uBirthExpr
  rw [p3u_schedule_odd]
  exact p3u_pairs_eval o b x ρ n X

theorem p3u_birth_wait (n : TreeN) (L : List (TreeN × TreeN)) (h : p3uBirthSchedule n = (L,none)) (X : H) :
    eval (p3uBirthExpr o b x ρ (TreeN.succ n)) X = eval (p3uBirthExpr o b x ρ n) X := by
  unfold p3uBirthExpr
  rw [p3uBirthSchedule.eq_def]; dsimp only [TreeN.succ,UnaryPath.extend]; rw [h]

theorem p3u_birth_close (n i : TreeN) (L : List (TreeN × TreeN)) (h : p3uBirthSchedule n = (L,some i)) (X : H) :
    eval (p3uBirthExpr o b x ρ (TreeN.succ n)) X =
      addH (eval (p3oNormalizedDirectedExpr o b x ρ i n) X) (eval (p3uBirthExpr o b x ρ n) X) := by
  unfold p3uBirthExpr
  rw [p3uBirthSchedule.eq_def]; dsimp only [TreeN.succ,UnaryPath.extend]; rw [h] <;> rfl

theorem p3u_birth_completed_read (n : TreeN) :
    eval (p3uBirthExpr o b x ρ (p3gTwice (TreeN.succ n))) (e (p3gTwice n)) = e (TreeN.succ (p3gTwice n)) := by
  rw [p3u_birth_even,← p3i_pair_unit_realize o b x ρ (p3gTwice n),p3l_global_J_realized_truncated]
  unfold p3iPairJTruncated
  rw [p3i_pair_unit_J_odd]
  have h : p3iCutMask (p3gTwice (TreeN.succ n)) (TreeN.succ (p3gTwice n)) = true :=
    decide_eq_true (TreeN.lt_succ_self (TreeN.succ (p3gTwice n)))
  rw [p3i_pair_mask_unit_fixed o b x ρ _ _ h,p3i_pair_unit_realize]

theorem p3u_birth_strong (A : V) : OmegaHaarCompletionConverges o
    (fun n => eval (p3uBirthExpr o b x ρ (p3gTwice n)) (R A)) (R (J A)) := by
  have he : (fun n => eval (p3uBirthExpr o b x ρ (p3gTwice n)) (R A)) =
      fun n => eval (p3kGlobalJExpr o b x ρ n) (R A) := funext (fun n => p3u_birth_even o b x ρ n (R A))
  rw [he]
  exact p3k_global_J_component o b x ρ (R A) A (fun _ => rfl)

theorem p3u_birth_component (X : H) (A : V) (h : ∀ i, p3iPairCoefficient o b x ρ A i = E (e i) X) :
    OmegaHaarCompletionConverges o (fun n => eval (p3uBirthExpr o b x ρ (p3gTwice n)) X) (R (J A)) := by
  have he : (fun n => eval (p3uBirthExpr o b x ρ (p3gTwice n)) X) =
      fun n => eval (p3kGlobalJExpr o b x ρ n) X := funext (fun n => p3u_birth_even o b x ρ n X)
  rw [he]
  exact p3k_global_J_component o b x ρ X A h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3uBirthSchedule
#print axioms LocalStar.Rootless.p3uCompletedPairs
#print axioms LocalStar.Rootless.p3u_schedule_even
#print axioms LocalStar.Rootless.p3u_schedule_odd
#print axioms LocalStar.Rootless.p3uPairListExpr
#print axioms LocalStar.Rootless.p3uBirthExpr
#print axioms LocalStar.Rootless.p3u_row_pair_eval
#print axioms LocalStar.Rootless.p3u_pairs_eval
#print axioms LocalStar.Rootless.p3u_birth_even
#print axioms LocalStar.Rootless.p3u_birth_odd
#print axioms LocalStar.Rootless.p3u_birth_strong
#print axioms LocalStar.Rootless.p3u_birth_component

#print axioms LocalStar.Rootless.p3u_birth_wait
#print axioms LocalStar.Rootless.p3u_birth_close
#print axioms LocalStar.Rootless.p3u_birth_completed_read
