import Phase3_0026.QuaternionPath
import Phase3_0025.SignGeometry
import Phase3_0022.SignedResponse

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3aaParityDebt (σ τ : TreeN → Bool) : TreeN → Bool
  | [] => false
  | _::n => !(p3aaParityDebt σ τ n == (!(σ n == τ n)))

def p3aaStage (σ τ : TreeN → Bool) (n i : TreeN) : Bool :=
  if TreeN.PathLT i n then τ i else if i = n then !(σ i == p3aaParityDebt σ τ n) else σ i

theorem p3aa_stage_prefix (σ τ : TreeN → Bool) (n i : TreeN) (h : TreeN.PathLT i n) :
    p3aaStage σ τ n i = τ i := by
  unfold p3aaStage
  rw [ite_eq_left h]

theorem p3aa_stage_outside (σ τ : TreeN → Bool) (n i : TreeN) (h : TreeN.PathLT n i) :
    p3aaStage σ τ n i = σ i := by
  unfold p3aaStage
  have hn : ¬ TreeN.PathLT i n := TreeN.not_lt_of_le (TreeN.le_of_lt h)
  have he : i ≠ n := by
    intro hi; subst i; exact hn h
  rw [ite_eq_right hn,ite_eq_right he]

theorem p3aa_stage_zero (σ τ : TreeN → Bool) (i : TreeN) : p3aaStage σ τ TreeN.zero i = σ i := by
  unfold p3aaStage
  rw [ite_eq_right (TreeN.not_lt_zero i)]
  by_cases h : i = TreeN.zero
  · rw [ite_eq_left h]
    change (!(σ i == false)) = σ i
    cases σ i <;> rfl
  · rw [ite_eq_right h]

theorem p3aa_stage_eventual (σ τ : TreeN → Bool) (i : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n → p3aaStage σ τ n i = τ i :=
  ⟨TreeN.succ i,fun n h => p3aa_stage_prefix σ τ n i (TreeN.lt_of_succ_le h)⟩

theorem p3aa_parity_succ (σ τ : TreeN → Bool) (n : TreeN) :
    p3aaParityDebt σ τ (TreeN.succ n) = !(p3aaParityDebt σ τ n == (!(σ n == τ n))) := rfl

theorem p3aa_stage_middle (σ τ : TreeN → Bool) (n : TreeN) :
    p3aaStage σ τ n n = !(σ n == p3aaParityDebt σ τ n) := by
  unfold p3aaStage
  rw [ite_eq_right (TreeN.not_lt_of_le (TreeN.le_refl n)),ite_eq_left rfl]

theorem p3aa_stage_step_left (σ τ : TreeN → Bool) (n : TreeN) :
    (p3aaStage σ τ (TreeN.succ n) n == p3aaStage σ τ n n) = !(p3aaParityDebt σ τ (TreeN.succ n)) := by
  rw [p3aa_stage_prefix σ τ _ n (TreeN.lt_succ_self n),p3aa_stage_middle,p3aa_parity_succ]
  cases σ n <;> cases τ n <;> cases p3aaParityDebt σ τ n <;> rfl

theorem p3aa_stage_step_right (σ τ : TreeN → Bool) (n : TreeN) :
    (p3aaStage σ τ (TreeN.succ n) (TreeN.succ n) == p3aaStage σ τ n (TreeN.succ n)) = !(p3aaParityDebt σ τ (TreeN.succ n)) := by
  rw [p3aa_stage_middle,p3aa_stage_outside σ τ n _ (TreeN.lt_succ_self n)]
  cases σ (TreeN.succ n) <;> cases p3aaParityDebt σ τ (TreeN.succ n) <;> rfl

theorem p3aa_stage_step_outside (σ τ : TreeN → Bool) (n i : TreeN) (hn : i ≠ n) (hs : i ≠ TreeN.succ n) :
    p3aaStage σ τ (TreeN.succ n) i = p3aaStage σ τ n i := by
  rcases TreeN.lt_or_eq_or_gt i n with h | h | h
  · rw [p3aa_stage_prefix σ τ _ i (TreeN.lt_trans h (TreeN.lt_succ_self n)),p3aa_stage_prefix σ τ _ i h]
  · exact False.elim (hn h)
  · have hl := TreeN.succ_le_of_lt h
    rcases TreeN.lt_or_eq_or_gt i (TreeN.succ n) with hi | hi | hi
    · exact False.elim ((TreeN.not_lt_of_le hl) hi)
    · exact False.elim (hs hi)
    · rw [p3aa_stage_outside σ τ _ i hi,p3aa_stage_outside σ τ _ i h]

private theorem p3aa_bit_flip_of_beq_false (s t : Bool) (h : (s == t) = false) : s = (t == false) := by
  cases s <;> cases t <;> cases h <;> rfl

private theorem p3aa_bit_eq_of_beq_true (s t : Bool) (h : (s == t) = true) : s = t := by
  cases s <;> cases t <;> cases h <;> rfl

theorem p3aa_cross_indices_ne (n : TreeN) : TreeN.succ (p3gTwice n) ≠ p3gTwice (TreeN.succ n) := by
  intro h
  have he := congrArg p3gPairAddress h
  rw [p3g_address_odd,p3g_address_even] at he
  have hb := congrArg (fun z : TreeN × Bool => z.2) he
  cases hb

private theorem p3aa_cross_even_mask (n k : TreeN) :
    p3zPlaneMask (TreeN.succ (p3gTwice n)) (p3gTwice (TreeN.succ n)) (p3gTwice k) =
      if k = TreeN.succ n then false else true := by
  have h : p3gTwice k ≠ TreeN.succ (p3gTwice n) := by
    intro he
    have hh := congrArg p3gPairAddress he
    rw [p3g_address_even,p3g_address_odd] at hh
    have hb := congrArg (fun z : TreeN × Bool => z.2) hh
    cases hb
  unfold p3zPlaneMask
  rw [ite_eq_right h]
  by_cases hk : k = TreeN.succ n
  · subst k; rw [ite_eq_left rfl,ite_eq_left rfl]
  · have hh : p3gTwice k ≠ p3gTwice (TreeN.succ n) := by
      intro he
      have hd := congrArg p3gPairAddress he
      rw [p3g_address_even,p3g_address_even] at hd
      exact hk (congrArg Prod.fst hd)
    rw [ite_eq_right hh,ite_eq_right hk]

private theorem p3aa_cross_odd_mask (n k : TreeN) :
    p3zPlaneMask (TreeN.succ (p3gTwice n)) (p3gTwice (TreeN.succ n)) (TreeN.succ (p3gTwice k)) =
      if k = n then false else true := by
  have h : TreeN.succ (p3gTwice k) ≠ p3gTwice (TreeN.succ n) := by
    intro he
    have hh := congrArg p3gPairAddress he
    rw [p3g_address_odd,p3g_address_even] at hh
    have hb := congrArg (fun z : TreeN × Bool => z.2) hh
    cases hb
  unfold p3zPlaneMask
  by_cases hk : k = n
  · subst k; rw [ite_eq_left rfl,ite_eq_left rfl]
  · have hh : TreeN.succ (p3gTwice k) ≠ TreeN.succ (p3gTwice n) := by
      intro he
      have hd := congrArg p3gPairAddress he
      rw [p3g_address_odd,p3g_address_odd] at hd
      exact hk (congrArg Prod.fst hd)
    rw [ite_eq_right hh,ite_eq_right h,ite_eq_right hk]

theorem p3aa_cross_induced_bits (n k : TreeN) :
    p3zInducedBits (p3zPlaneMask (TreeN.succ (p3gTwice n)) (p3gTwice (TreeN.succ n))) k =
      if k = n then false else if k = TreeN.succ n then false else true := by
  unfold p3zInducedBits
  rw [p3aa_cross_even_mask,p3aa_cross_odd_mask]
  by_cases hk : k = n
  · subst k
    rw [ite_eq_right (TreeN.ne_of_lt (TreeN.lt_succ_self n)),ite_eq_left rfl] <;> rfl
  · rw [ite_eq_right hk,ite_eq_right hk]
    by_cases hs : k = TreeN.succ n
    · rw [ite_eq_left hs] <;> rfl
    · rw [ite_eq_right hs] <;> rfl

theorem p3aa_stage_step_stay (σ τ : TreeN → Bool) (n : TreeN) (h : p3aaParityDebt σ τ (TreeN.succ n) = false) :
    p3aaStage σ τ (TreeN.succ n) = p3aaStage σ τ n := by
  funext k
  by_cases hk : k = n
  · subst k
    have he := p3aa_stage_step_left σ τ n
    rw [h] at he
    exact p3aa_bit_eq_of_beq_true _ _ he
  · by_cases hs : k = TreeN.succ n
    · subst k
      have he := p3aa_stage_step_right σ τ n
      rw [h] at he
      exact p3aa_bit_eq_of_beq_true _ _ he
    · exact p3aa_stage_step_outside σ τ n k hk hs

theorem p3aa_stage_step_flip (σ τ : TreeN → Bool) (n : TreeN) (h : p3aaParityDebt σ τ (TreeN.succ n) = true) :
    p3aaStage σ τ (TreeN.succ n) = fun k => p3aaStage σ τ n k ==
      p3zInducedBits (p3zPlaneMask (TreeN.succ (p3gTwice n)) (p3gTwice (TreeN.succ n))) k := by
  funext k
  rw [p3aa_cross_induced_bits]
  by_cases hk : k = n
  · subst k; rw [ite_eq_left rfl]
    have he := p3aa_stage_step_left σ τ n
    rw [h] at he
    exact p3aa_bit_flip_of_beq_false _ _ he
  · rw [ite_eq_right hk]
    by_cases hs : k = TreeN.succ n
    · subst k; rw [ite_eq_left rfl]
      have he := p3aa_stage_step_right σ τ n
      rw [h] at he
      exact p3aa_bit_flip_of_beq_false _ _ he
    · rw [ite_eq_right hs,p3aa_stage_step_outside σ τ n k hk hs]
      cases p3aaStage σ τ n k <;> rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "T" => p3zConjugatedJ o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ

theorem p3aa_stage_strong (σ τ : TreeN → Bool) (A : V) :
    OmegaHaarCompletionConverges o (fun n => R (Jσ (p3aaStage σ τ n) A)) (R (Jσ τ A)) :=
  ((p3y_signed_strong_iff o b x ρ (p3aaStage σ τ) τ).2 (p3aa_stage_eventual σ τ)) A

def p3aaSignedPlane (σ : TreeN → Bool) (i j : TreeN) (a d : TreeR QStar) (A : V) : V :=
  D (p3vOddMask σ) (T i j a d (D (p3vOddMask σ) A))

local notation "S" => p3aaSignedPlane o b x ρ

theorem p3aa_diagonal_neg (s : TreeN → Bool) (A : V) : D s (A₋ A) = A₋ (D s A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (A₋ A)) i = c (A₋ (D s A)) i
  rw [p3v_diagonal_coeff,p3i_coeff_neg,p3i_coeff_neg,p3v_diagonal_coeff,mul_neg]

theorem p3aa_signed_plane_skew (σ : TreeN → Bool) (i j : TreeN) (a d : TreeR QStar) (A B : V) :
    E (S σ i j a d A) B = -E A (S σ i j a d B) := by
  unfold p3aaSignedPlane
  rw [p3v_diagonal_adjoint o b x ρ _ (T i j a d (D (p3vOddMask σ) A)) B,p3z_conjugated_skew,p3v_diagonal_adjoint]

theorem p3aa_signed_plane_square (σ : TreeN → Bool) (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar)
    (hc : a*a+d*d = 𝟙) (A : V) : S σ i j a d (S σ i j a d A) = A₋ A := by
  unfold p3aaSignedPlane
  rw [p3v_diagonal_involution,p3z_conjugated_square o b x ρ i j h a d hc,p3aa_diagonal_neg,p3v_diagonal_involution]

theorem p3aa_signed_plane_pair (σ : TreeN → Bool) (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar)
    (hc : a*a+d*d = 𝟙) (A B : V) : E (S σ i j a d A) (S σ i j a d B) = E A B := by
  unfold p3aaSignedPlane
  rw [p3v_diagonal_pair,p3z_conjugated_pair o b x ρ i j h a d hc,p3v_diagonal_pair]

theorem p3aa_signed_plane_start (σ : TreeN → Bool) (i j : TreeN) (h : i ≠ j) (A : V) : S σ i j 𝟙 𝟘 A = Jσ σ A := by
  unfold p3aaSignedPlane p3vSignedJ
  rw [p3z_conjugated_one o b x ρ i j h]

theorem p3aa_diagonal_signed (s σ : TreeN → Bool) (A : V) : D (p3vOddMask s) (Jσ σ (D (p3vOddMask s) A)) = Jσ (fun n => s n == σ n) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D (p3vOddMask s) (Jσ σ (D (p3vOddMask s) A))) i = c (Jσ (fun n => s n == σ n) A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3v_diagonal_coeff,p3v_odd_mask_even,p3v_signed_coeff_even,p3v_diagonal_coeff,p3v_odd_mask_odd,p3v_signed_coeff_even]
    change (𝟙 : TreeR QStar)*(-(p3iSign (σ n)*(p3iSign (s n)*c A (TreeN.succ (p3gTwice n))))) = _
    rw [one_mul,← mul_assoc,mul_comm (p3iSign (σ n)) (p3iSign (s n)),p3z_sign_product]
  · rw [p3v_diagonal_coeff,p3v_odd_mask_odd,p3v_signed_coeff_odd,p3v_diagonal_coeff,p3v_odd_mask_even,p3v_signed_coeff_odd]
    change p3iSign (s n)*(p3iSign (σ n)*((𝟙 : TreeR QStar)*c A (p3gTwice n))) = _
    rw [one_mul,← mul_assoc,p3z_sign_product]

theorem p3aa_signed_plane_end (σ : TreeN → Bool) (i j : TreeN) (h : i ≠ j) (A : V) :
    S σ i j (-𝟙) 𝟘 A = Jσ (fun n => σ n == p3zInducedBits (p3zPlaneMask i j) n) A := by
  unfold p3aaSignedPlane
  rw [p3z_conjugated_minus_one o b x ρ i j h,p3aa_diagonal_signed]

theorem p3aa_stage_step_response (σ τ : TreeN → Bool) (n : TreeN) (h : p3aaParityDebt σ τ (TreeN.succ n) = true) (A : V) :
    S (p3aaStage σ τ n) (TreeN.succ (p3gTwice n)) (p3gTwice (TreeN.succ n)) (-𝟙) 𝟘 A = Jσ (p3aaStage σ τ (TreeN.succ n)) A := by
  rw [p3aa_signed_plane_end o b x ρ _ _ _ (p3aa_cross_indices_ne n)]
  exact congrArg (fun s => Jσ s A) (p3aa_stage_step_flip σ τ n h).symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3aaParityDebt
#print axioms LocalStar.Rootless.p3aaStage
#print axioms LocalStar.Rootless.p3aa_stage_prefix
#print axioms LocalStar.Rootless.p3aa_stage_outside
#print axioms LocalStar.Rootless.p3aa_stage_zero
#print axioms LocalStar.Rootless.p3aa_stage_eventual
#print axioms LocalStar.Rootless.p3aa_parity_succ
#print axioms LocalStar.Rootless.p3aa_stage_middle
#print axioms LocalStar.Rootless.p3aa_stage_step_left
#print axioms LocalStar.Rootless.p3aa_stage_step_right
#print axioms LocalStar.Rootless.p3aa_stage_step_outside
#print axioms LocalStar.Rootless.p3aa_cross_indices_ne
#print axioms LocalStar.Rootless.p3aa_cross_induced_bits
#print axioms LocalStar.Rootless.p3aa_stage_step_stay
#print axioms LocalStar.Rootless.p3aa_stage_step_flip
#print axioms LocalStar.Rootless.p3aa_stage_strong
#print axioms LocalStar.Rootless.p3aaSignedPlane
#print axioms LocalStar.Rootless.p3aa_diagonal_neg
#print axioms LocalStar.Rootless.p3aa_signed_plane_skew
#print axioms LocalStar.Rootless.p3aa_signed_plane_square
#print axioms LocalStar.Rootless.p3aa_signed_plane_pair
#print axioms LocalStar.Rootless.p3aa_signed_plane_start
#print axioms LocalStar.Rootless.p3aa_diagonal_signed
#print axioms LocalStar.Rootless.p3aa_signed_plane_end
#print axioms LocalStar.Rootless.p3aa_stage_step_response
