import Phase3_0030.ParallelPath
import Phase3_0024.UnitSign
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "ev" => p3gTwice
local notation "od" => (fun n => TreeN.succ (p3gTwice n))
local notation "p" => p3aaParityDebt
local notation "m" => (fun σ τ n => p3aaParityDebt σ τ (TreeN.succ n))

theorem p3ae_even_odd_ne (n k : TreeN) : ev n ≠ od k := by
  intro h
  have he := congrArg p3gPairAddress h
  rw [p3g_address_even,p3g_address_odd] at he
  have hb := congrArg (fun z : TreeN × Bool => z.2) he
  cases hb

theorem p3ae_even_injective : Function.Injective ev := by
  intro n k h
  have he := congrArg p3gPairAddress h
  rw [p3g_address_even,p3g_address_even] at he
  exact congrArg Prod.fst he

theorem p3ae_parity_agreement (σ τ : TreeN → Bool) (n : TreeN)
    (h : ∀ k, TreeN.PathLT k n → σ k = τ k) : p σ τ n = false := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change p σ τ (TreeN.succ n) = false
    rw [p3aa_parity_succ,ih (fun k hk => h k (TreeN.lt_trans hk (TreeN.lt_succ_self n))),h n (TreeN.lt_succ_self n)]
    cases τ n <;> rfl

theorem p3ae_first_difference (σ τ : TreeN → Bool) (n : TreeN) (hn : σ n ≠ τ n) :
    ∃ j, σ j ≠ τ j ∧ ∀ k, TreeN.PathLT k j → σ k = τ k := by
  let f : TreeN → Bool := fun k => !(σ k == τ k)
  have hf : f n = true := by
    change !(σ n == τ n) = true
    generalize σ n = a at hn ⊢
    generalize τ n = b at hn ⊢
    cases a <;> cases b <;> first | rfl | exact False.elim (hn rfl)
  let j := TreeQ.findFirst f n
  have hj : f j = true := TreeQ.findFirst_true hf
  refine ⟨j,?_,?_⟩
  · intro he
    change !(σ j == τ j) = true at hj
    rw [he,beq_self_eq_true] at hj
    cases hj
  · intro k hk
    have he := (TreeQ.findFirst_spec f n).1 k hk
    change (!(σ k == τ k)) = false at he
    generalize σ k = a at he ⊢
    generalize τ k = b at he ⊢
    cases a <;> cases b <;> first | rfl | cases he

theorem p3ae_first_debt_rise (σ τ : TreeN → Bool) (n : TreeN) (hn : σ n ≠ τ n) :
    ∃ j, p σ τ j = false ∧ p σ τ (TreeN.succ j) = true := by
  obtain ⟨j,hj,hpre⟩ := p3ae_first_difference σ τ n hn
  have h := p3ae_parity_agreement σ τ j hpre
  refine ⟨j,h,?_⟩
  rw [p3aa_parity_succ,h]
  generalize σ j = a at hj ⊢
  generalize τ j = b at hj ⊢
  cases a <;> cases b <;> first | rfl | exact False.elim (hj rfl)

theorem p3ae_sign_product_square (s : Bool) (d : TreeR QStar) :
    (d*p3iSign s)*(d*p3iSign s) = d*d := by
  cases s with
  | false => change (d*(-𝟙))*(d*(-𝟙)) = _; rw [mul_neg,mul_one,neg_mul_neg]
  | true => change (d*𝟙)*(d*𝟙) = _; rw [mul_one]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "G" => p3adRealRotation o b x ρ
local notation "T" => p3adParallelJ o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "t" => p3pTransfer o b x ρ

theorem p3ae_rotation_even_inactive (σ τ : TreeN → Bool) (a d : TreeR QStar) (A : V) (n : TreeN)
    (h : p σ τ n = false) : c (G (m σ τ) a d A) (ev n) = c A (ev n) := by
  cases n with
  | nil => exact p3ad_rotation_zero o b x ρ _ a d A
  | cons v n =>
    cases v
    change c (G (m σ τ) a d A) (ev (TreeN.succ n)) = c A (ev (TreeN.succ n))
    rw [p3ad_rotation_even]
    change (if p σ τ (TreeN.succ n) then _ else _) = _
    rw [show p σ τ (TreeN.succ n) = false from h]; rfl

theorem p3ae_rotation_odd_off_unit (m' : TreeN → Bool) (a d : TreeR QStar) (n k : TreeN)
    (h : TreeN.succ k ≠ n) : c (G m' a d (u (ev n))) (od k) = 𝟘 := by
  have he : ev (TreeN.succ k) ≠ ev n := fun h' => h (p3ae_even_injective h')
  rw [p3ad_rotation_odd,p3j_unit_offdiag o b x ρ _ _ (p3ae_even_odd_ne n k).symm,
    p3j_unit_offdiag o b x ρ _ _ he,mul_zero,mul_zero,neg_zero,add_zero]
  cases m' k <;> rfl

theorem p3ae_cross_read (σ τ : TreeN → Bool) (a d : TreeR QStar) (n : TreeN)
    (h0 : p σ τ n = false) (h1 : p σ τ (TreeN.succ n) = true) :
    c (T σ τ a d (u (ev n))) (ev (TreeN.succ n)) = d*p3iSign (σ n) := by
  let B := G (m σ τ) a (-d) (u (ev n))
  have hb : c B (ev n) = 𝟙 := by
    change c (G (m σ τ) a (-d) (u (ev n))) (ev n) = _
    rw [p3ae_rotation_even_inactive o b x ρ σ τ a (-d) _ n h0,p3k_unit_coefficient_self]
  have hn : TreeN.succ (TreeN.succ n) ≠ n :=
    (TreeN.ne_of_lt (TreeN.lt_trans (TreeN.lt_succ_self n) (TreeN.lt_succ_self (TreeN.succ n)))).symm
  have hz : c B (od (TreeN.succ n)) = 𝟘 :=
    p3ae_rotation_odd_off_unit o b x ρ _ a (-d) n (TreeN.succ n) hn
  change c (G (m σ τ) a d (Jσ σ B)) (ev (TreeN.succ n)) = _
  rw [p3ad_rotation_even]
  change (if p σ τ (TreeN.succ n) then a*c (Jσ σ B) (ev (TreeN.succ n))+d*c (Jσ σ B) (od n) else _) = _
  rw [h1]; change a*c (Jσ σ B) (ev (TreeN.succ n))+d*c (Jσ σ B) (od n) = _
  rw [p3v_signed_coeff_even,p3v_signed_coeff_odd,hz,hb,mul_zero,neg_zero,mul_zero,mul_one,zero_add]

theorem p3ae_cross_transfer (σ τ : TreeN → Bool) (a d : TreeR QStar) (n : TreeN)
    (h0 : p σ τ n = false) (h1 : p σ τ (TreeN.succ n) = true) :
    t (T σ τ a d) (ev n) (ev (TreeN.succ n)) = d*d := by
  unfold p3pTransfer
  rw [p3ae_cross_read o b x ρ σ τ a d n h0 h1]
  exact p3ae_sign_product_square (σ n) d

theorem p3ae_cross_J_zero (n : TreeN) : t J (ev n) (ev (TreeN.succ n)) = 𝟘 := by
  apply p3q_J_transfer_off
  rw [p3q_partner_even]
  exact (p3aa_cross_indices_ne n).symm

theorem p3ae_parallel_not_optimal_rise (σ τ : TreeN → Bool) (a d : TreeR QStar)
    (hc : a*a+d*d = 𝟙) (hd : d ≠ 𝟘) (n : TreeN)
    (h0 : p σ τ n = false) (h1 : p σ τ (TreeN.succ n) = true) :
    ¬ p3tCofinalOptimal o b x ρ (T σ τ a d) := by
  intro ho
  have ht := p3t_cofinal_transfer_eq o b x ρ (T σ τ a d)
    (p3ad_parallel_skew o b x ρ σ τ a d hc)
    (fun A => by rw [p3ad_parallel_pair o b x ρ σ τ a d hc]; exact TreeR.le_refl _) ho (ev n) (ev (TreeN.succ n))
  rw [p3ae_cross_transfer o b x ρ σ τ a d n h0 h1,p3ae_cross_J_zero] at ht
  exact hd ((omegaReal_square_eq_zero_iff d).1 ht)

theorem p3ae_parallel_not_optimal (σ τ : TreeN → Bool) (a d : TreeR QStar)
    (hc : a*a+d*d = 𝟙) (hd : d ≠ 𝟘) (n : TreeN) (hn : σ n ≠ τ n) :
    ¬ p3tCofinalOptimal o b x ρ (T σ τ a d) := by
  obtain ⟨j,h0,h1⟩ := p3ae_first_debt_rise σ τ n hn
  exact p3ae_parallel_not_optimal_rise o b x ρ σ τ a d hc hd j h0 h1

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ae_even_odd_ne
#print axioms LocalStar.Rootless.p3ae_even_injective
#print axioms LocalStar.Rootless.p3ae_parity_agreement
#print axioms LocalStar.Rootless.p3ae_first_difference
#print axioms LocalStar.Rootless.p3ae_first_debt_rise
#print axioms LocalStar.Rootless.p3ae_sign_product_square
#print axioms LocalStar.Rootless.p3ae_rotation_even_inactive
#print axioms LocalStar.Rootless.p3ae_rotation_odd_off_unit
#print axioms LocalStar.Rootless.p3ae_cross_read
#print axioms LocalStar.Rootless.p3ae_cross_transfer
#print axioms LocalStar.Rootless.p3ae_cross_J_zero
#print axioms LocalStar.Rootless.p3ae_parallel_not_optimal_rise
#print axioms LocalStar.Rootless.p3ae_parallel_not_optimal
