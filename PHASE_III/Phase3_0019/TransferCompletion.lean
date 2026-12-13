import Phase3_0019.TransferTail
import Rootless_Global.G0j33LimitGradientEnergyBound
import Rootless_Global.G0j34StrongGradientEnergyConvergence

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "dq" => p3fIncrementQ b (x::ρ)
local notation "C" => (dq TreeN.zero+dq TreeN.zero)
local notation "Bq" => (fun n => p3cTailQ b (Word.depth (x::ρ)) (b+n))

def p3sScoreModulus (k : TreeN) : TreeN :=
  p3bArityModulus b (Word.depth (x::ρ)) (omegaCylinderTraceModulus C k)

theorem p3s_score_tail_small (k n : TreeN) (hn : TreeN.PathLE (p3sScoreModulus b x ρ k) n) :
    TreeR.ofQ C*TreeR.ofQ (Bq n) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let j := omegaCylinderTraceModulus C k
  have hC : (𝟘 : QStar) ≤ C := by
    have hp := TOField.le_of_lt (p3f_incrementQ_pos b x ρ TreeN.zero)
    have hh := TOField.add_le_add hp hp
    rw [zero_add] at hh
    exact hh
  have hmod : TreeN.PathLE (p3bArityModulus b (Word.depth (x::ρ)) j) (b+n) := by
    apply TreeN.le_trans hn
    rw [TreeN.add_comm b n]
    exact TreeN.le_add n b
  have hB : Bq n ≤ eps (K := QStar) j := p3b_arity_modulus_bound b (Word.depth (x::ρ)) j (b+n) hmod
  have h1 := TOField.mul_le_mul_of_nonneg_left hC hB
  have h2 := omegaCylinderTraceModulus_bound C hC k j (TreeN.le_refl j)
  have h3 := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
  rw [mul_one] at h3
  rw [← TreeR.ofQ_mul]
  exact TreeR.ofQ_le_ofQ (TOField.le_trans h1 (TOField.le_trans h2 h3))
end

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "W" => p3sScore o b x ρ
local notation "P" => p3gPrefix
local notation "S" => SComplex.sumRL
local notation "dq" => p3fIncrementQ b (x::ρ)

theorem p3s_score_cauchy (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) : TreeR.RCauchyMod (W T) (p3sScoreModulus b x ρ) := by
  intro k i j hki hkj
  rcases TreeN.lt_or_eq_or_gt i j with h | h | h
  · have hh := (p3s_score_tail o b x ρ T hs hi i j (TreeN.le_of_lt h)).1
    have he := TreeR.add_le_add_left (W T j) (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))
    rw [TreeR.ofQ_zero,add_zero] at he
    exact TreeR.le_trans hh he
  · subst i
    have he := TreeR.add_le_add_left (W T j) (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k))
    rw [TreeR.ofQ_zero,add_zero] at he
    exact he
  · have hh := (p3s_score_tail o b x ρ T hs hi j i (TreeN.le_of_lt h)).2
    rw [← TreeR.ofQ_add] at hh
    exact TreeR.le_trans hh (TreeR.add_le_add_left (W T j) (p3s_score_tail_small b x ρ k j hkj))

theorem p3s_score_limit_of_approx (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (q : TreeN → QStar) (M : TreeN → TreeN)
    (hq : TreeR.ApproxData (W T) q M) : ∃ L, TreeR.ConvergesTo (W T) L :=
  TreeR.limit_of_approx (p3s_score_cauchy o b x ρ T hs hi) hq

def p3sJScoreQ (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) : QStar :=
  sumL (P n) (fun i => sumL (P n) (fun j => if j = p3qPartner i then p3fIncrementQ b (x::ρ) i*p3fIncrementQ b (x::ρ) j else 𝟘))

theorem p3s_J_score_rational (n : TreeN) : W J n = TreeR.ofQ (p3sJScoreQ b x ρ n) := by
  unfold p3sScore p3sJScoreQ
  rw [← p3p_actual_weighted_score o b x ρ (P n) J]
  unfold p3pWeightedScore p3pDoubleSum
  rw [← SComplex.sumRL_ofQ]
  apply SComplex.sumRL_congr
  intro i hi
  rw [← SComplex.sumRL_ofQ]
  apply SComplex.sumRL_congr
  intro j hj
  dsimp only
  by_cases h : j = p3qPartner i
  · subst j
    rw [ite_eq_left rfl,p3q_J_partner_transfer,mul_one,TreeR.ofQ_mul]
  · rw [ite_eq_right h,p3q_J_transfer_off o b x ρ i j h,mul_zero,TreeR.ofQ_zero]

theorem p3s_J_approx_data : TreeR.ApproxData (W J) (p3sJScoreQ b x ρ) (fun k => k) := by
  apply TreeR.approxData_of_pointwise
  intro i
  rw [p3s_J_score_rational o b x ρ i]
  have he := TreeR.add_le_add_left (TreeR.ofQ (p3sJScoreQ b x ρ i)) (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) i))
  rw [TreeR.ofQ_zero,add_zero] at he
  exact ⟨he,he⟩

def p3sJLimit : TreeR QStar := TreeR.mkR (TreeR.approxSeq
  (p3s_score_cauchy o b x ρ J (p3h_pair_J_skew o b x ρ)
    (fun X => by rw [p3h_pair_J_isometry]; exact TreeR.le_refl _)) (p3s_J_approx_data o b x ρ))

theorem p3s_J_limit_converges : TreeR.ConvergesTo (W J) (p3sJLimit o b x ρ) := by
  unfold p3sJLimit
  exact fun k => ⟨_,fun i hi => TreeR.approxSeq_converges
    (p3s_score_cauchy o b x ρ J (p3h_pair_J_skew o b x ρ)
      (fun X => by rw [p3h_pair_J_isometry]; exact TreeR.le_refl _)) (p3s_J_approx_data o b x ρ) k i hi⟩

theorem p3s_score_limit_optimal (T : V → V) (hs : ∀ X Y, E (T X) Y = -E X (T Y))
    (hi : ∀ X, E (T X) (T X) ≤ E X X) (L : TreeR QStar) (hL : TreeR.ConvergesTo (W T) L) :
    L ≤ p3sJLimit o b x ρ :=
  omegaConverges_le_of_pointwise _ _ _ _ hL (p3s_J_limit_converges o b x ρ) (p3r_score_optimal o b x ρ T hs hi)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3sScoreModulus
#print axioms LocalStar.Rootless.p3s_score_tail_small
#print axioms LocalStar.Rootless.p3s_score_cauchy
#print axioms LocalStar.Rootless.p3s_score_limit_of_approx
#print axioms LocalStar.Rootless.p3sJScoreQ
#print axioms LocalStar.Rootless.p3s_J_score_rational
#print axioms LocalStar.Rootless.p3s_J_approx_data
#print axioms LocalStar.Rootless.p3sJLimit
#print axioms LocalStar.Rootless.p3s_J_limit_converges
#print axioms LocalStar.Rootless.p3s_score_limit_optimal
