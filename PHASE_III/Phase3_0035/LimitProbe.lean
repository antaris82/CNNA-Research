import Phase3_0035.OperatorTopology
import Phase3_0022.SignCovariance
import Phase3_0014.DirectedCoupling

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "Jσ" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "c" => p3iPairCoefficient o b x ρ
local notation "ev" => p3gTwice
local notation "M" => p3iPairMask o b x ρ
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "d" => (fun i => ofQ (p3fIncrementQ b (x::ρ) i))

theorem p3ai_limit_coeff_square (A : V) (hA : R A = L) (i : TreeN) : c A i*c A i = d i := by
  have h := p3j_limit_scaled_increment o b x ρ i
  rw [← hA] at h
  change omegaHaarCompletion_scale o (c A i) (p3fUnitIncrement o b (x::ρ) i) = p3bPathIncrement o b (x::ρ) i at h
  have he := congrArg (fun X => omegaHaarCompletion_pair o X X) h
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc,
    p3f_unit_increment_self o b x ρ i,mul_one,p3f_increment_pair_rational] at he
  exact he

theorem p3ai_coefficient_square_bound (A : V) (i : TreeN) : c A i*c A i ≤ E A A := by
  have hb := p3g_bessel o b x ρ [i] (show NodupL [i] from ⟨fun h => h.elim,True.intro⟩) (R A)
  change c A i*c A i+𝟘 ≤ E A A at hb
  rw [add_zero] at hb
  exact hb

theorem p3ai_four_mul_ge (q : TreeR QStar) (hq : 𝟘 ≤ q) : q ≤ (omegaRealTwo*omegaRealTwo)*q := by
  have h := TreeR.add_le_add_left q hq
  rw [add_zero] at h
  have h₂ : q+q ≤ (q+q)+(q+q) := by
    have hq₂ := TreeR.add_le_add hq hq
    rw [add_zero] at hq₂
    have he := TreeR.add_le_add_left (q+q) hq₂
    rw [add_zero] at he
    exact he
  rw [mul_assoc,omegaRealTwo_mul_eq_add (omegaRealTwo*q),omegaRealTwo_mul_eq_add q]
  exact TreeR.le_trans h h₂

theorem p3ai_limit_probe_gap (A : V) (hA : R A = L) (σ τ : Ray Bool) (i : TreeN) (hi : σ i ≠ τ i) :
    d (ev i) ≤ δ (R (Jσ σ A)) (R (Jσ τ A)) := by
  let B := M (p3yDifferenceMask σ τ) A
  have hb : c B (ev i) = c A (ev i) := by
    unfold B
    rw [p3i_pair_mask_coeff]
    have he : p3yDifferenceMask σ τ (ev i) = true := by
      unfold p3yDifferenceMask
      rw [p3g_address_even]
      change (!(σ i == τ i)) = true
      cases hs : σ i <;> cases ht : τ i
      · exact False.elim (hi (hs.trans ht.symm))
      · rfl
      · rfl
      · exact False.elim (hi (hs.trans ht.symm))
    rw [he] <;> rfl
  have h := p3ai_coefficient_square_bound o b x ρ B (ev i)
  rw [hb,p3ai_limit_coeff_square o b x ρ A hA] at h
  rw [p3y_signed_distance_exact]
  exact TreeR.le_trans h (p3ai_four_mul_ge _ (omegaHaarCompletion_pair_nonneg o (R B)))

theorem p3ai_limit_probe_prefix (A : V) (hA : R A = L) (r : TreeN) :
    ∃ k : TreeN, ∀ σ τ : Ray Bool,
      δ (R (Jσ σ A)) (R (Jσ τ A)) ≤ ofQ (eps (K := QStar) k) → Ray.Agree r σ τ := by
  obtain ⟨k,hk⟩ := TOField.exists_eps_lt (p3f_incrementQ_pos b x ρ (ev r))
  refine ⟨k,fun σ τ h => Ray.agree_of_pointwise (fun i hi => ?_)⟩
  cases hs : σ i <;> cases ht : τ i
  · rfl
  · have hn : σ i ≠ τ i := fun he => Bool.noConfusion (hs.symm.trans (he.trans ht))
    have hp := p3ai_limit_probe_gap o b x ρ A hA σ τ i hn
    have hd := p3n_increment_decreases b x ρ (ev i) (ev r) ((p3y_twice_lt_iff i r).2 hi)
    exact False.elim (TreeR.not_lt_of_le h (TreeR.lt_of_lt_of_le (TreeR.lt_trans (TreeR.ofQ_lt_ofQ hk) hd) hp))
  · have hn : σ i ≠ τ i := fun he => Bool.noConfusion (hs.symm.trans (he.trans ht))
    have hp := p3ai_limit_probe_gap o b x ρ A hA σ τ i hn
    have hd := p3n_increment_decreases b x ρ (ev i) (ev r) ((p3y_twice_lt_iff i r).2 hi)
    exact False.elim (TreeR.not_lt_of_le h (TreeR.lt_of_lt_of_le (TreeR.lt_trans (TreeR.ofQ_lt_ofQ hk) hd) hp))
  · rfl

def p3aiLimitProbeOpen (A : V) (U : Ray Bool → Prop) : Prop :=
  ∀ σ, U σ → ∃ k : TreeN, ∀ τ : Ray Bool,
    δ (R (Jσ σ A)) (R (Jσ τ A)) ≤ ofQ (eps (K := QStar) k) → U τ

theorem p3ai_limit_probe_open_iff (A : V) (hA : R A = L) (U : Ray Bool → Prop) :
    p3aiLimitProbeOpen o b x ρ A U ↔ (Ray.prefixTopology Bool).IsOpen U := by
  constructor
  · intro h σ hσ
    obtain ⟨k,hk⟩ := h σ hσ
    obtain ⟨r,hr⟩ := p3ah_single_probe_prefix o b x ρ A k
    exact ⟨r,fun τ ht => hk τ (hr σ τ (Ray.agree_symm ht))⟩
  · intro h σ hσ
    obtain ⟨r,hr⟩ := h σ hσ
    obtain ⟨k,hk⟩ := p3ai_limit_probe_prefix o b x ρ A hA r
    exact ⟨k,fun τ ht => hr τ (Ray.agree_symm (hk σ τ ht))⟩

theorem p3ai_one_fixed_probe_exists : ∃ A : V, R A = L ∧ ∀ U : Ray Bool → Prop,
    p3aiLimitProbeOpen o b x ρ A U ↔ p3ahSignedStrongOpen o b x ρ U := by
  obtain ⟨A,hA⟩ := p3j_limit_in_pair_image o b x ρ
  exact ⟨A,hA,fun U => (p3ai_limit_probe_open_iff o b x ρ A hA U).trans (p3ah_strong_open_iff_prefix o b x ρ U).symm⟩

local notation "O" => p3aiOptimalOperator o b x ρ
local notation "enc" => p3aiEncode o b x ρ
local notation "dec" => p3aiDecode o b x ρ

theorem p3ai_operator_single_probe_open (A : V) (hA : R A = L) (U : O → Prop) :
    (p3aiOperatorTopology o b x ρ).IsOpen U ↔
      ∀ T, U T → ∃ k : TreeN, ∀ S : O,
        δ (R (T.val A)) (R (S.val A)) ≤ ofQ (eps (K := QStar) k) → U S := by
  change p3aiOperatorOpen o b x ρ U ↔ _
  rw [p3ai_operator_prefix_open]
  constructor
  · intro h T hT
    have ht : U (enc (dec T)) := by rw [p3ai_encode_decode]; exact hT
    obtain ⟨k,hk⟩ := (p3ai_limit_probe_open_iff o b x ρ A hA _).2 h (dec T) ht
    refine ⟨k,fun S hS => ?_⟩
    have he : U (enc (dec S)) := hk (dec S) (by
      change δ (R ((enc (dec T)).val A)) (R ((enc (dec S)).val A)) ≤ _
      rw [p3ai_encode_decode,p3ai_encode_decode]
      exact hS)
    rw [p3ai_encode_decode] at he
    exact he
  · intro h
    apply (p3ai_limit_probe_open_iff o b x ρ A hA _).1
    intro σ hσ
    obtain ⟨k,hk⟩ := h (enc σ) hσ
    exact ⟨k,fun τ ht => hk (enc τ) ht⟩

theorem p3ai_limit_probe_separates (A : V) (hA : R A = L) (σ τ : Ray Bool)
    (h : Jσ σ A = Jσ τ A) : σ = τ := by
  apply Ray.eq_of_agree_all
  intro r
  obtain ⟨k,hk⟩ := p3ai_limit_probe_prefix o b x ρ A hA r
  apply hk σ τ
  rw [h]
  unfold r73HaarSqDist omegaHaarCompletion_difference
  rw [omegaHaarCompletion_add_neg_cancel]
  have he := (omegaHaarCompletion_energy_zero_iff o _).2 (omegaHaarCompletion_zero_pinned o)
  rw [he]
  exact TreeR.le_of_lt (TreeR.zero_lt_ofQ_eps k)

theorem p3ai_limit_probe_operator_injective (A : V) (hA : R A = L) :
    Function.Injective (fun T : O => T.val A) := by
  intro T S h
  apply p3ai_decode_injective o b x ρ
  apply p3ai_limit_probe_separates o b x ρ A hA
  have ht := congrArg (fun U : O => U.val A) (p3ai_encode_decode o b x ρ T)
  have hs := congrArg (fun U : O => U.val A) (p3ai_encode_decode o b x ρ S)
  exact ht.trans (h.trans hs.symm)


end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ai_limit_coeff_square
#print axioms LocalStar.Rootless.p3ai_coefficient_square_bound
#print axioms LocalStar.Rootless.p3ai_four_mul_ge
#print axioms LocalStar.Rootless.p3ai_limit_probe_gap
#print axioms LocalStar.Rootless.p3ai_limit_probe_prefix
#print axioms LocalStar.Rootless.p3aiLimitProbeOpen
#print axioms LocalStar.Rootless.p3ai_limit_probe_open_iff
#print axioms LocalStar.Rootless.p3ai_one_fixed_probe_exists
#print axioms LocalStar.Rootless.p3ai_operator_single_probe_open
#print axioms LocalStar.Rootless.p3ai_limit_probe_separates
#print axioms LocalStar.Rootless.p3ai_limit_probe_operator_injective
