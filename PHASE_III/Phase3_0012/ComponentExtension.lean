import Phase3_0006.ChainHilbert
import Phase3_0007.ChainCoordinates
import Phase3_0007.PairedSeries
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Phase3_0011.GlobalMatrixUnits
import Phase3_0010.OrthogonalComponent
import Phase3_0009.PairDynamics
import Phase3_0009.PairMasks
import Phase3_0009.ProjectionLimits
import Phase3_0011.ResponseExpressions
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G559HaarCommutatorSkew
import Rootless_Global.G557HaarCompletionModuleLaws

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "addH" => omegaHaarCompletion_add o
local notation "negH" => omegaHaarCompletion_neg o
local notation "Δ" => omegaHaarCompletion_difference o

def p3lComponent (X : H) (A : V) : Prop := ∀ i, c A i = E (e i) X

def p3lJExt (X Y : H) : Prop := ∃ A : V, p3lComponent o b x ρ X A ∧ Y = R (J A)

theorem p3l_component_realized (A : V) : p3lComponent o b x ρ (R A) A := fun _ => rfl

theorem p3l_component_add (X Y : H) (A B : V) (hA : p3lComponent o b x ρ X A) (hB : p3lComponent o b x ρ Y B) :
    p3lComponent o b x ρ (addH X Y) (A₊ A B) := by
  intro i
  rw [p3i_coeff_add,hA i,hB i,omegaHaarCompletion_pair_add_right]

theorem p3l_component_scale (r : TreeR QStar) (X : H) (A : V) (hA : p3lComponent o b x ρ X A) :
    p3lComponent o b x ρ (S r X) (Aₛ r A) := by
  intro i
  rw [p3i_coeff_scale,hA i,omegaHaarCompletion_pair_scale_right]

theorem p3l_JExt_domain (X : H) : (∃ Y, p3lJExt o b x ρ X Y) ↔ ∃ μ, p3jCoefficientTail o b x ρ X μ := by
  constructor
  · rintro ⟨Y,A,hA,hY⟩
    exact (p3j_component_tail_iff o b x ρ X).2 ⟨A,hA⟩
  · intro h
    obtain ⟨A,hA⟩ := (p3j_component_tail_iff o b x ρ X).1 h
    exact ⟨R (J A),A,hA,rfl⟩

theorem p3l_JExt_unique (X Y W : H) (hY : p3lJExt o b x ρ X Y) (hW : p3lJExt o b x ρ X W) : Y = W := by
  obtain ⟨A,hA,rfl⟩ := hY
  obtain ⟨B,hB,rfl⟩ := hW
  rw [p3j_component_unique o b x ρ X A B hA hB]

theorem p3l_JExt_realized (A : V) : p3lJExt o b x ρ (R A) (R (J A)) :=
  ⟨A,p3l_component_realized o b x ρ A,rfl⟩

theorem p3l_JExt_square (X : H) (A : V) (hA : p3lComponent o b x ρ X A) :
    p3lJExt o b x ρ X (R (J A)) ∧ p3lJExt o b x ρ (R (J A)) (negH (R A)) := by
  refine ⟨⟨A,hA,rfl⟩,J A,p3l_component_realized o b x ρ (J A),?_⟩
  rw [p3h_pair_J_square,p3h_pair_realize_neg]

theorem p3l_JExt_square_unique (X Y W : H) (A : V) (hA : p3lComponent o b x ρ X A)
    (hY : p3lJExt o b x ρ X Y) (hW : p3lJExt o b x ρ Y W) : W = negH (R A) := by
  obtain ⟨h1,h2⟩ := p3l_JExt_square o b x ρ X A hA
  have hy := p3l_JExt_unique o b x ρ X Y (R (J A)) hY h1
  rw [hy] at hW
  exact p3l_JExt_unique o b x ρ _ W _ hW h2

theorem p3l_JExt_add (X Y W Z : H) (hX : p3lJExt o b x ρ X W) (hY : p3lJExt o b x ρ Y Z) :
    p3lJExt o b x ρ (addH X Y) (addH W Z) := by
  obtain ⟨A,hA,rfl⟩ := hX
  obtain ⟨B,hB,rfl⟩ := hY
  refine ⟨A₊ A B,p3l_component_add o b x ρ X Y A B hA hB,?_⟩
  rw [p3h_pair_J_add,p3h_pair_realize_add]

theorem p3l_JExt_scale (r : TreeR QStar) (X Y : H) (hX : p3lJExt o b x ρ X Y) :
    p3lJExt o b x ρ (S r X) (S r Y) := by
  obtain ⟨A,hA,rfl⟩ := hX
  refine ⟨Aₛ r A,p3l_component_scale o b x ρ r X A hA,?_⟩
  rw [p3h_pair_J_scale,p3h_pair_realize_scale]

theorem p3l_component_pair_left (X : H) (A B : V) (hA : p3lComponent o b x ρ X A) : E X (R B) = E (R A) (R B) := by
  apply CRing.eq_of_add_neg_eq_zero
  rw [← omegaHaarCompletion_pair_difference_left]
  exact p3j_component_residual o b x ρ X A hA B

theorem p3l_JExt_skew (X Y W Z : H) (hX : p3lJExt o b x ρ X W) (hY : p3lJExt o b x ρ Y Z) : E W Y = -E X Z := by
  obtain ⟨A,hA,rfl⟩ := hX
  obtain ⟨B,hB,rfl⟩ := hY
  rw [omegaHaarCompletion_pair_comm o (R (J A)) Y,p3l_component_pair_left o b x ρ Y B (J A) hB,
    omegaHaarCompletion_pair_comm o (R B) (R (J A)),p3l_component_pair_left o b x ρ X A (J B) hA]
  exact p3h_pair_J_skew o b x ρ A B

theorem p3l_JExt_energy (X Y : H) (hX : p3lJExt o b x ρ X Y) :
    ∃ A : V, p3lComponent o b x ρ X A ∧ E Y Y = E (R A) (R A) ∧ E X X = E Y Y + E (Δ X (R A)) (Δ X (R A)) := by
  obtain ⟨A,hA,rfl⟩ := hX
  have he : E (R (J A)) (R (J A)) = E (R A) (R A) := p3h_pair_J_isometry o b x ρ A A
  refine ⟨A,hA,he,?_⟩
  rw [he]
  exact p3j_component_pythagoras o b x ρ X A hA

theorem p3l_JExt_contraction (X Y : H) (hX : p3lJExt o b x ρ X Y) : E Y Y ≤ E X X := by
  obtain ⟨A,hA,he,hp⟩ := p3l_JExt_energy o b x ρ X Y hX
  rw [hp]
  have h := TreeR.add_le_add_left (E Y Y) (omegaHaarCompletion_pair_nonneg o (Δ X (R A)))
  rw [add_zero] at h
  exact h

theorem p3l_JExt_strong (X Y : H) (hX : p3lJExt o b x ρ X Y) :
    OmegaHaarCompletionConverges o (fun n => r181ResponseEval o (p3kGlobalJExpr o b x ρ n) X) Y := by
  obtain ⟨A,hA,rfl⟩ := hX
  exact p3k_global_J_component o b x ρ X A hA

theorem p3l_global_J_realized_truncated (n : TreeN) (A : V) :
    r181ResponseEval o (p3kGlobalJExpr o b x ρ n) (R A) = R (p3iPairJTruncated o b x ρ n A) := by
  unfold p3kGlobalJExpr
  rw [p3k_global_sum_realized]
  exact p3k_eval_J_expr o b x ρ n A

theorem p3l_mask_idem (s : TreeN → Bool) (A : V) :
    p3iPairMask o b x ρ s (p3iPairMask o b x ρ s A) = p3iPairMask o b x ρ s A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (p3iPairMask o b x ρ s (p3iPairMask o b x ρ s A)) i = c (p3iPairMask o b x ρ s A) i
  rw [p3i_pair_mask_coeff,p3i_pair_mask_coeff]
  cases h : s i <;> rfl

theorem p3l_pair_truncated_square (n : TreeN) (A : V) :
    p3iPairJTruncated o b x ρ n (p3iPairJTruncated o b x ρ n A) =
      p3iPairMask o b x ρ (p3iCutMask (p3gTwice n)) (p3hPairNeg o b x ρ A) := by
  unfold p3iPairJTruncated
  rw [p3i_mask_commutes_J o b x ρ _ (p3i_even_cut_mask n),p3h_pair_J_square,p3l_mask_idem]

theorem p3l_global_J_square_component (n : TreeN) (X : H) (A : V) (hA : p3lComponent o b x ρ X A) :
    r181ResponseEval o (p3kGlobalJExpr o b x ρ n) (r181ResponseEval o (p3kGlobalJExpr o b x ρ n) X) =
      p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)) (negH (R A)) := by
  have h : r181ResponseEval o (p3kGlobalJExpr o b x ρ n) X = r181ResponseEval o (p3kGlobalJExpr o b x ρ n) (R A) :=
    p3k_global_sum_component o b x ρ _ X A hA
  rw [h,p3l_global_J_realized_truncated,p3l_global_J_realized_truncated,p3l_pair_truncated_square,p3i_pair_mask_realizes_projection,p3h_pair_realize_neg]

theorem p3l_global_J_square_strong (X : H) (A : V) (hA : p3lComponent o b x ρ X A) :
    OmegaHaarCompletionConverges o (fun n => r181ResponseEval o (p3kGlobalJExpr o b x ρ n)
      (r181ResponseEval o (p3kGlobalJExpr o b x ρ n) X)) (negH (R A)) := by
  have he : (fun n => r181ResponseEval o (p3kGlobalJExpr o b x ρ n)
      (r181ResponseEval o (p3kGlobalJExpr o b x ρ n) X)) =
      fun n => p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)) (R (p3hPairNeg o b x ρ A)) := by
    funext n
    rw [p3l_global_J_square_component o b x ρ n X A hA,p3h_pair_realize_neg]
  rw [he,← p3h_pair_realize_neg]
  exact p3h_pair_prefix_converges o b x ρ (p3hPairNeg o b x ρ A)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3lComponent
#print axioms LocalStar.Rootless.p3lJExt
#print axioms LocalStar.Rootless.p3l_component_realized
#print axioms LocalStar.Rootless.p3l_component_add
#print axioms LocalStar.Rootless.p3l_component_scale
#print axioms LocalStar.Rootless.p3l_JExt_domain
#print axioms LocalStar.Rootless.p3l_JExt_unique
#print axioms LocalStar.Rootless.p3l_JExt_realized
#print axioms LocalStar.Rootless.p3l_JExt_square
#print axioms LocalStar.Rootless.p3l_JExt_square_unique
#print axioms LocalStar.Rootless.p3l_JExt_add
#print axioms LocalStar.Rootless.p3l_JExt_scale
#print axioms LocalStar.Rootless.p3l_component_pair_left
#print axioms LocalStar.Rootless.p3l_JExt_skew
#print axioms LocalStar.Rootless.p3l_JExt_energy
#print axioms LocalStar.Rootless.p3l_JExt_contraction
#print axioms LocalStar.Rootless.p3l_JExt_strong
#print axioms LocalStar.Rootless.p3l_global_J_realized_truncated
#print axioms LocalStar.Rootless.p3l_mask_idem
#print axioms LocalStar.Rootless.p3l_pair_truncated_square
#print axioms LocalStar.Rootless.p3l_global_J_square_component
#print axioms LocalStar.Rootless.p3l_global_J_square_strong
