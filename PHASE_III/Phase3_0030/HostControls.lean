import Phase3_0029.ShiftedRotation
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "G" => p3acNamedRotation o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (p3gTwice n))

theorem p3ad_name_indep (m : TreeN → Bool) (a d a' d' : CSeq QStar)
    (h : mkR a*mkR a+mkR d*mkR d = 𝟙) (h' : mkR a'*mkR a'+mkR d'*mkR d' = 𝟙)
    (ha : mkR a = mkR a') (hd : mkR d = mkR d') (A : V) : G m a d h A = G m a' d' h' A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G m a d h A) i = c (G m a' d' h' A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (G m a d h A) TreeN.zero = c (G m a' d' h' A) TreeN.zero
      rw [p3ac_rotation_zero,p3ac_rotation_zero]
    | cons u n =>
      cases u
      change c (G m a d h A) (ev (TreeN.succ n)) = c (G m a' d' h' A) (ev (TreeN.succ n))
      rw [p3ac_rotation_even,p3ac_rotation_even,ha,hd]
  · rw [p3ac_rotation_odd,p3ac_rotation_odd,ha,hd]

theorem p3ad_named_endpoint (σ τ : TreeN → Bool) (a d : CSeq QStar) (h : mkR a*mkR a+mkR d*mkR d = 𝟙)
    (ha : mkR a = -𝟙) (hd : mkR d = 𝟘) (A : V) :
    G (fun n => p3aaParityDebt σ τ (TreeN.succ n)) a d h A = D (p3acDebtMask σ τ) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (G (fun n => p3aaParityDebt σ τ (TreeN.succ n)) a d h A) i = c (D (p3acDebtMask σ τ) A) i
  rw [p3v_diagonal_coeff]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · cases n with
    | nil =>
      change c (G (fun n => p3aaParityDebt σ τ (TreeN.succ n)) a d h A) TreeN.zero = p3iSign (p3acDebtMask σ τ TreeN.zero) * c A TreeN.zero
      rw [p3ac_rotation_zero,p3ac_debt_mask_zero]
      change c A TreeN.zero = 𝟙 * c A TreeN.zero
      rw [one_mul]
    | cons u n =>
      cases u
      change c (G (fun n => p3aaParityDebt σ τ (TreeN.succ n)) a d h A) (ev (TreeN.succ n)) = p3iSign (p3acDebtMask σ τ (ev (TreeN.succ n))) * c A (ev (TreeN.succ n))
      rw [p3ac_rotation_even,p3ac_debt_mask_even]
      dsimp only
      cases hp : p3aaParityDebt σ τ (TreeN.succ n)
      · change c A (ev (TreeN.succ n)) = 𝟙 * c A (ev (TreeN.succ n))
        rw [one_mul]
      · change mkR a*c A (ev (TreeN.succ n))+mkR d*c A (od n) = (-𝟙) * c A (ev (TreeN.succ n))
        rw [ha,hd,zero_mul,add_zero]
  · rw [p3ac_rotation_odd,p3ac_debt_mask_odd]
    dsimp only
    cases hp : p3aaParityDebt σ τ (TreeN.succ n)
    · change c A (od n) = 𝟙 * c A (od n)
      rw [one_mul]
    · change mkR a*c A (od n)+ -(mkR d*c A (ev (TreeN.succ n))) = (-𝟙) * c A (od n)
      rw [ha,hd,zero_mul,neg_zero,add_zero]
end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3ad_name_indep
#print axioms LocalStar.Rootless.p3ad_named_endpoint
