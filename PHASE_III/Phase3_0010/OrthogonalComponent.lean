import Phase3_0007.SquareSeries
import Phase3_0008.PairedAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G556HaarCompletionProjectionGeometry
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_F0_A0.PrimitiveOmegaCore
import Foundation.Algebra
import Phase3_0009.ApproximationClosure
import Phase3_0009.PairMasks
import Phase3_0007.ChainCoordinates
import Phase3_0007.PairedSeries
import Phase3_0006.ChainHilbert
import Phase3_0002.Independence
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "c" => p3iPairCoefficient o b x ρ
local notation "Δ" => omegaHaarCompletion_difference o

def p3jCoefficientTail (X : R174Vector o) (μ : TreeN → TreeN) : Prop :=
  ∀ k n m, TreeN.PathLE (μ k) n → TreeN.PathLE n m →
    p3gSquareSum (fun i => E (e i) X) (p3gTwice m) + -p3gSquareSum (fun i => E (e i) X) (p3gTwice n) ≤ TreeR.ofQ (eps (K := QStar) k)

theorem p3j_component_exists (X : R174Vector o) (μ : TreeN → TreeN) (hμ : p3jCoefficientTail o b x ρ X μ) :
    ∃ A : H, ∀ i, c A i = E (e i) X := by
  obtain ⟨names,hnames⟩ := p3g_coefficient_names_exist o b (x::ρ) X
  let S : P3gStreams := ⟨fun n => names (p3gTwice n),fun n => names (TreeN.succ (p3gTwice n))⟩
  have hc : p3gStreamCoeff S = fun i => E (e i) X := by
    funext i
    rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
    · rw [p3g_stream_even]; exact hnames _
    · rw [p3g_stream_odd]; exact hnames _
  let D : P3gBlockData := ⟨S,μ,by
    intro k n m hn hm
    rw [hc]
    exact hμ k n m hn hm⟩
  refine ⟨p3hPairClass o b x ρ D,fun i => ?_⟩
  change E (e i) (p3gBlockLimit o b x ρ D) = E (e i) X
  rw [p3g_block_limit_coefficient]
  exact congrFun hc i

theorem p3j_orthogonal_to_realized (Z : R174Vector o) (hZ : ∀ i, E (e i) Z = 𝟘) (A : H) : E Z (R A) = 𝟘 := by
  induction A using Quotient.ind with
  | _ D =>
    change E Z (p3gBlockLimit o b x ρ D) = 𝟘
    apply p3f_pair_zero_of_strong_limit o _ _ Z (p3g_block_limit_converges o b x ρ D)
    intro n
    unfold p3gBlockPartial p3gPartial
    rw [p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_eq_zero
    intro i hi
    rw [omegaHaarCompletion_pair_comm o Z (e i),hZ i,mul_zero]

theorem p3j_component_residual (X : R174Vector o) (A : H) (h : ∀ i, c A i = E (e i) X) (B : H) : E (Δ X (R A)) (R B) = 𝟘 := by
  apply p3j_orthogonal_to_realized o b x ρ _ _ B
  intro i
  rw [omegaHaarCompletion_pair_difference_right,show E (e i) (R A) = c A i from rfl,h i,add_neg_cancel]

theorem p3j_component_unique (X : R174Vector o) (A B : H) (hA : ∀ i, c A i = E (e i) X) (hB : ∀ i, c B i = E (e i) X) : A = B := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  exact (hA i).trans (hB i).symm

theorem p3j_component_pythagoras (X : R174Vector o) (A : H) (h : ∀ i, c A i = E (e i) X) :
    E X X = E (R A) (R A) + E (Δ X (R A)) (Δ X (R A)) := by
  have h1 : E X (R A) = E (R A) (R A) := by
    apply CRing.eq_of_add_neg_eq_zero
    rw [← omegaHaarCompletion_pair_difference_left]
    exact p3j_component_residual o b x ρ X A h A
  have h2 : E (R A) X = E (R A) (R A) := (omegaHaarCompletion_pair_comm o _ _).trans h1
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,h1,h2,add_neg_cancel,neg_zero,add_zero,add_comm (E (R A) (R A)),LocalStar.sub_add_cancel']

theorem p3j_component_tail_iff (X : R174Vector o) : (∃ μ, p3jCoefficientTail o b x ρ X μ) ↔ ∃ A : H, ∀ i, c A i = E (e i) X := by
  constructor
  · rintro ⟨μ,hμ⟩
    exact p3j_component_exists o b x ρ X μ hμ
  · rintro ⟨A,hA⟩
    induction A using Quotient.ind with
    | _ D =>
      refine ⟨D.modulus,?_⟩
      have hc : p3gStreamCoeff D.streams = fun i => E (e i) X := by
        funext i
        rw [← p3g_block_limit_coefficient o b x ρ D i]
        exact hA i
      intro k n m hn hm
      have hh := D.tail k n m hn hm
      rw [hc] at hh
      exact hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3jCoefficientTail
#print axioms LocalStar.Rootless.p3j_component_exists
#print axioms LocalStar.Rootless.p3j_orthogonal_to_realized
#print axioms LocalStar.Rootless.p3j_component_residual
#print axioms LocalStar.Rootless.p3j_component_unique
#print axioms LocalStar.Rootless.p3j_component_pythagoras
#print axioms LocalStar.Rootless.p3j_component_tail_iff
