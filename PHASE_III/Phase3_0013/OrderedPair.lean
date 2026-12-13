import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0009.PairMasks
import Phase3_0009.PairDynamics
import Phase3_0009.ProjectionLimits
import Phase3_0011.MatrixUnits
import Phase3_0007.PairedSeries
import ConsolidatedR84.SqrtTotal
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "even" => p3gTwice

theorem p3m_coeff_pair (A : V) (i : TreeN) : c A i = E (u i) A := by
  unfold p3iPairCoefficient p3hPairE
  rw [p3i_pair_unit_realize]

theorem p3m_pair_symm (A B : V) : E A B = E B A := omegaHaarCompletion_pair_comm o (R A) (R B)

theorem p3m_pair_scale_left (a : TreeR QStar) (A B : V) : E (Aₛ a A) B = a * E A B := by
  unfold p3hPairE
  rw [p3h_pair_realize_scale,omegaHaarCompletion_pair_scale_left]

theorem p3m_scale_neg_vector (a : TreeR QStar) (A : V) : Aₛ a (A₋ A) = Aₛ (-a) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (Aₛ a (A₋ A)) i = c (Aₛ (-a) A) i
  rw [p3i_coeff_scale,p3i_coeff_neg,p3i_coeff_scale,mul_neg,neg_mul]

theorem p3m_unit_J_reverse (n : TreeN) : J (u (TreeN.succ (even n))) = A₋ (u (even n)) := by
  calc
    _ = J (J (u (even n))) := congrArg J (p3i_pair_unit_J_odd o b x ρ n).symm
    _ = _ := p3h_pair_J_square o b x ρ _

def p3mOrderedCompatible (T : V → V) : Prop :=
  (∀ A B, E (T A) B = -E A (T B)) ∧
  (∀ A, E (T A) (T A) = E A A) ∧
  (∀ A, T (T A) = A₋ A) ∧
  (∀ n, ∃ a : TreeR QStar, 𝟘 ≤ a ∧ T (u (even n)) = Aₛ a (u (TreeN.succ (even n))))

theorem p3m_ordered_J_compatible : p3mOrderedCompatible o b x ρ J := by
  refine ⟨p3h_pair_J_skew o b x ρ,fun A => p3h_pair_J_isometry o b x ρ A A,
    p3h_pair_J_square o b x ρ,fun n => ⟨𝟙,?_,?_⟩⟩
  · rw [← TreeR.ofQ_one,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (show (𝟘 : QStar) ≤ 𝟙 from TOField.zero_le_one)
  · rw [p3h_pair_scale_one,p3i_pair_unit_J_odd]

theorem p3m_ordered_unit_forward (T : V → V) (h : p3mOrderedCompatible o b x ρ T) (n : TreeN) :
    T (u (even n)) = u (TreeN.succ (even n)) := by
  obtain ⟨a,ha,hu⟩ := h.2.2.2 n
  have hn := h.2.1 (u (even n))
  rw [hu,p3m_pair_scale_left,p3h_pair_E_scale_right,p3i_pair_unit_energy,mul_one,p3i_pair_unit_energy] at hn
  have h1 : (𝟘 : TreeR QStar) ≤ 𝟙 := by
    rw [← TreeR.ofQ_one,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (show (𝟘 : QStar) ≤ 𝟙 from TOField.zero_le_one)
  have he : a = 𝟙 := r83C_nonneg_square_root_unique a 𝟙 ha h1 (hn.trans (one_mul _).symm)
  rw [hu,he,p3h_pair_scale_one]

theorem p3m_ordered_unit_reverse (T : V → V) (h : p3mOrderedCompatible o b x ρ T) (n : TreeN) :
    T (u (TreeN.succ (even n))) = A₋ (u (even n)) := by
  calc
    _ = T (T (u (even n))) := congrArg T (p3m_ordered_unit_forward o b x ρ T h n).symm
    _ = _ := h.2.2.1 _

theorem p3m_ordered_J_unique (T : V → V) (h : p3mOrderedCompatible o b x ρ T) (A : V) : T A = J A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (T A) i = c (J A) i
  have hs : ∀ B, E B (T A) = -E (T B) A := by
    intro B
    rw [h.1 B A,neg_neg]
  have he : ∀ i, c (T A) i = -E (T (u i)) A := by
    intro i
    rw [p3m_coeff_pair,hs]
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [he,p3m_ordered_unit_forward o b x ρ T h,p3i_pair_J_even,p3m_coeff_pair]
  · rw [he,p3m_ordered_unit_reverse o b x ρ T h,p3i_pair_J_odd,p3m_coeff_pair]
    change -omegaHaarCompletion_pair o (R (A₋ (u (even n)))) (R A) = _
    rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_neg_left,neg_neg] <;> rfl

theorem p3m_ordered_orientation (T : V → V) (h : p3mOrderedCompatible o b x ρ T) (n : TreeN) :
    c (T (u (even n))) (TreeN.succ (even n)) = 𝟙 := by
  rw [p3m_ordered_unit_forward o b x ρ T h,p3k_unit_coefficient_self]

theorem p3m_reverse_not_ordered : ¬ p3mOrderedCompatible o b x ρ (fun A => A₋ (J A)) := by
  intro h
  have he := p3m_ordered_orientation o b x ρ (fun A => A₋ (J A)) h TreeN.zero
  change c (A₋ (J (u (even TreeN.zero)))) (TreeN.succ (even TreeN.zero)) = 𝟙 at he
  rw [p3i_coeff_neg,p3i_pair_J_odd,p3k_unit_coefficient_self] at he
  have hq : TreeR.ofQ (-(𝟙 : QStar)) = TreeR.ofQ 𝟙 := by
    rw [TreeR.ofQ_neg,TreeR.ofQ_one]
    exact he
  exact one_ne_zero' (eq_zero_of_eq_neg (TreeR.ofQ_injective hq).symm)

def p3mPairFrame (n : TreeN) (s t : TreeR QStar) : V := A₊ (Aₛ s (u (even n))) (Aₛ t (u (TreeN.succ (even n))))

theorem p3m_pair_frame_J (n : TreeN) (s t : TreeR QStar) : J (p3mPairFrame o b x ρ n s t) = p3mPairFrame o b x ρ n (-t) s := by
  unfold p3mPairFrame
  rw [p3h_pair_J_add,p3h_pair_J_scale,p3h_pair_J_scale,p3i_pair_unit_J_odd,p3m_unit_J_reverse,
    p3m_scale_neg_vector,p3h_pair_add_comm]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3m_coeff_pair
#print axioms LocalStar.Rootless.p3m_pair_symm
#print axioms LocalStar.Rootless.p3m_pair_scale_left
#print axioms LocalStar.Rootless.p3m_scale_neg_vector
#print axioms LocalStar.Rootless.p3m_unit_J_reverse
#print axioms LocalStar.Rootless.p3mOrderedCompatible
#print axioms LocalStar.Rootless.p3m_ordered_J_compatible
#print axioms LocalStar.Rootless.p3m_ordered_unit_forward
#print axioms LocalStar.Rootless.p3m_ordered_unit_reverse
#print axioms LocalStar.Rootless.p3m_ordered_J_unique
#print axioms LocalStar.Rootless.p3m_ordered_orientation
#print axioms LocalStar.Rootless.p3m_reverse_not_ordered
#print axioms LocalStar.Rootless.p3mPairFrame
#print axioms LocalStar.Rootless.p3m_pair_frame_J
