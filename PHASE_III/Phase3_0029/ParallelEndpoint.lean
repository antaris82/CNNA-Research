import Phase3_0027.SignedStages

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3acDebtMask (σ τ : TreeN → Bool) (i : TreeN) : Bool :=
  if (p3gPairAddress i).2 then !(p3aaParityDebt σ τ (TreeN.succ (p3gPairAddress i).1))
  else !(p3aaParityDebt σ τ (p3gPairAddress i).1)

theorem p3ac_debt_mask_even (σ τ : TreeN → Bool) (n : TreeN) :
    p3acDebtMask σ τ (p3gTwice n) = !(p3aaParityDebt σ τ n) := by
  unfold p3acDebtMask
  rw [p3g_address_even] <;> rfl

theorem p3ac_debt_mask_odd (σ τ : TreeN → Bool) (n : TreeN) :
    p3acDebtMask σ τ (TreeN.succ (p3gTwice n)) = !(p3aaParityDebt σ τ (TreeN.succ n)) := by
  unfold p3acDebtMask
  rw [p3g_address_odd] <;> rfl

theorem p3ac_debt_mask_zero (σ τ : TreeN → Bool) : p3acDebtMask σ τ TreeN.zero = true := rfl

theorem p3ac_debt_mask_plane (σ τ : TreeN → Bool) (n : TreeN) :
    p3acDebtMask σ τ (TreeN.succ (p3gTwice n)) = p3acDebtMask σ τ (p3gTwice (TreeN.succ n)) := by
  rw [p3ac_debt_mask_odd,p3ac_debt_mask_even]

theorem p3ac_debt_induces_target (σ τ : TreeN → Bool) (n : TreeN) :
    (p3zInducedBits (p3acDebtMask σ τ) n == σ n) = τ n := by
  unfold p3zInducedBits
  rw [p3ac_debt_mask_even,p3ac_debt_mask_odd,p3aa_parity_succ]
  cases p3aaParityDebt σ τ n <;> cases σ n <;> cases τ n <;> rfl

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ

theorem p3ac_diagonal_comp (s t : TreeN → Bool) (A : V) : D s (D t A) = D (fun i => s i == t i) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (D t A)) i = c (D (fun k => s k == t k) A) i
  rw [p3v_diagonal_coeff,p3v_diagonal_coeff,p3v_diagonal_coeff,← mul_assoc,p3z_sign_product]

theorem p3ac_diagonal_comm (s t : TreeN → Bool) (A : V) : D s (D t A) = D t (D s A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (D t A)) i = c (D t (D s A)) i
  simp only [p3v_diagonal_coeff]
  exact mul_left_comm _ _ _

theorem p3ac_parallel_endpoint (σ τ : TreeN → Bool) (A : V) :
    D (p3acDebtMask σ τ) (Jσ σ (D (p3acDebtMask σ τ) A)) = Jσ τ A := by
  let s := p3acDebtMask σ τ
  change D s (D (p3vOddMask σ) (J (D (p3vOddMask σ) (D s A)))) = Jσ τ A
  rw [p3ac_diagonal_comm o b x ρ s (p3vOddMask σ),p3ac_diagonal_comm o b x ρ (p3vOddMask σ) s A]
  rw [p3z_diagonal_conjugated_bits,p3aa_diagonal_signed]
  apply congrArg (fun z : TreeN → Bool => Jσ z A)
  funext n
  change (σ n == p3zInducedBits (p3acDebtMask σ τ) n) = τ n
  have h := p3ac_debt_induces_target σ τ n
  generalize σ n = z at h ⊢
  generalize p3zInducedBits (p3acDebtMask σ τ) n = w at h ⊢
  cases z <;> cases w <;> exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3acDebtMask
#print axioms LocalStar.Rootless.p3ac_debt_mask_even
#print axioms LocalStar.Rootless.p3ac_debt_mask_odd
#print axioms LocalStar.Rootless.p3ac_debt_mask_zero
#print axioms LocalStar.Rootless.p3ac_debt_mask_plane
#print axioms LocalStar.Rootless.p3ac_debt_induces_target
#print axioms LocalStar.Rootless.p3ac_diagonal_comp
#print axioms LocalStar.Rootless.p3ac_diagonal_comm
#print axioms LocalStar.Rootless.p3ac_parallel_endpoint
