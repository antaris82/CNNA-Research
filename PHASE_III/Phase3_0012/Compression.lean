import Phase3_0006.ChainHilbert
import Phase3_0007.PairedSeries
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Phase3_0011.GlobalMatrixUnits
import Phase3_0010.PresentedClosure
import Phase3_0002.Approximation
import Phase3_0002.Independence
import Phase3_0007.ChainCoordinates
import Phase3_0007.SquareSeries
import Phase3_0008.PairSpace
import Phase3_0008.PairSpaceLaws
import Phase3_0009.PairMasks
import Phase3_0009.ProjectionLimits
import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Rootless_Global.G702HaarResponseRankOne
import Rootless_Global.G598HaarHalfAnglePlane
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G550HaarCompletionBilinearEnergy
import ConsolidatedR73.HilbertBridges
import Rootless_Global.G426TrackedCylinderTrace
import TreeAnalysis.DyadicPrecision

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "P" => p3gFiniteProjection o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "S" => omegaHaarCompletion_scale o
local notation "A₊" => p3hPairAdd o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "O" => p3hPairZero o b x ρ
local notation "addH" => omegaHaarCompletion_add o
local notation "zeroH" => omegaHaarCompletion_zero o
local notation "eval" => r181ResponseEval o
local notation "δ" => r73HaarSqDist o
local notation "C" => (fun n => p3iPairMask o b x ρ (p3iCutMask (p3gTwice n)))
local notation "F" => (fun n => p3gPrefix (p3gTwice n))

def p3lPairSum (a : TreeN → TreeR QStar) : List TreeN → V
  | [] => O
  | i::I => A₊ (Aₛ (a i) (u i)) (p3lPairSum a I)

theorem p3l_pair_sum_realize (a : TreeN → TreeR QStar) (I : List TreeN) :
    R (p3lPairSum o b x ρ a I) = p3bFiniteLinearSum o I e a := by
  induction I with
  | nil => exact p3h_pair_realize_zero o b x ρ
  | cons i I ih =>
    change R (A₊ (Aₛ (a i) (u i)) (p3lPairSum o b x ρ a I)) = addH (S (a i) (e i)) (p3bFiniteLinearSum o I e a)
    rw [p3h_pair_realize_add,p3h_pair_realize_scale,p3i_pair_unit_realize,ih]

theorem p3l_prefix_pair_sum (n : TreeN) (A : V) : p3lPairSum o b x ρ (c A) (F n) = C n A := by
  apply p3h_pair_realize_injective o b x ρ
  rw [p3l_pair_sum_realize,p3i_pair_mask_realizes_projection] <;> rfl

theorem p3l_projection_add (I : List TreeN) (X Y : H) : P I (addH X Y) = addH (P I X) (P I Y) := by
  have h := p3j_finite_projection_selfAdjoint o b x ρ I
  apply omegaHaarCompletion_pair_ext o
  intro Z
  rw [← h Z _,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,h Z X,h Z Y]

def p3lColumnExpr (T : V → V) (i : TreeN) : List TreeN → R181ResponseExpr
  | [] => .scale 𝟘 .unit
  | j::I => .sum (.scale (c (T (u i)) j) (p3kGlobalMatrixExpr o b x ρ j i)) (p3lColumnExpr T i I)

theorem p3l_eval_column (T : V → V) (i : TreeN) (I : List TreeN) (X : H) :
    eval (p3lColumnExpr o b x ρ T i I) X = S (E (e i) X) (P I (R (T (u i)))) := by
  induction I with
  | nil =>
    change S 𝟘 X = S (E (e i) X) zeroH
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zeroVector]
  | cons j I ih =>
    change addH (S (c (T (u i)) j) (eval (p3kGlobalMatrixExpr o b x ρ j i) X)) (eval (p3lColumnExpr o b x ρ T i I) X) =
      S (E (e i) X) (addH (S (c (T (u i)) j) (e j)) (P I (R (T (u i)))))
    rw [p3k_eval_global_matrix,ih,omegaHaarCompletion_scale_add]
    unfold r184Outer
    rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm (c (T (u i)) j)]

def p3lCompressionExpr (T : V → V) (I : List TreeN) : List TreeN → R181ResponseExpr
  | [] => .scale 𝟘 .unit
  | i::L => .sum (p3lColumnExpr o b x ρ T i I) (p3lCompressionExpr T I L)

theorem p3l_eval_compression (T : V → V) (hz : T O = O)
    (ha : ∀ A B, T (A₊ A B) = A₊ (T A) (T B)) (hs : ∀ r A, T (Aₛ r A) = Aₛ r (T A))
    (I L : List TreeN) (A : V) :
    eval (p3lCompressionExpr o b x ρ T I L) (R A) = P I (R (T (p3lPairSum o b x ρ (c A) L))) := by
  induction L with
  | nil =>
    change S 𝟘 (R A) = P I (R (T O))
    rw [omegaHaarCompletion_scale_zero,hz,p3h_pair_realize_zero,r165SelfAdjoint_zero o _ (p3j_finite_projection_selfAdjoint o b x ρ I)]
  | cons i L ih =>
    change addH (eval (p3lColumnExpr o b x ρ T i I) (R A)) (eval (p3lCompressionExpr o b x ρ T I L) (R A)) =
      P I (R (T (A₊ (Aₛ (c A i) (u i)) (p3lPairSum o b x ρ (c A) L))))
    rw [p3l_eval_column,ih,ha,hs,p3h_pair_realize_add,p3h_pair_realize_scale,p3l_projection_add,
      r165SelfAdjoint_scale o _ (p3j_finite_projection_selfAdjoint o b x ρ I)] <;> rfl

theorem p3l_eval_prefix_compression (T : V → V) (hz : T O = O)
    (ha : ∀ A B, T (A₊ A B) = A₊ (T A) (T B)) (hs : ∀ r A, T (Aₛ r A) = Aₛ r (T A))
    (n : TreeN) (A : V) :
    eval (p3lCompressionExpr o b x ρ T (F n) (F n)) (R A) = P (F n) (R (T (C n A))) := by
  rw [p3l_eval_compression o b x ρ T hz ha hs,p3l_prefix_pair_sum]

theorem p3l_compression_error_bound (T : V → V) (K : TreeR QStar)
    (hK : ∀ A B, δ (R (T A)) (R (T B)) ≤ K * δ (R A) (R B))
    (n : TreeN) (A : V) :
    δ (R (T A)) (P (F n) (R (T (C n A)))) ≤ K * δ (R A) (P (F n) (R A)) + δ (R (T A)) (P (F n) (R (T A))) := by
  let G := F n
  let B := R (T A)
  let D := R (T (C n A))
  have hadj := p3j_finite_projection_selfAdjoint o b x ρ G
  have hi := p3j_finite_projection_idem o b x ρ G (p3g_prefix_nodup (p3gTwice n))
  change δ B (P G D) ≤ _
  unfold r73HaarSqDist
  rw [p3b_projection_error_split o (P G) hadj hi D B]
  apply TreeR.add_le_add_right
  have h := p3b_projection_contraction o (P G) hadj hi (omegaHaarCompletion_difference o B D)
  apply TreeR.le_trans h
  have hh := hK A (C n A)
  rw [p3i_pair_mask_realizes_projection] at hh
  exact hh

theorem p3l_compression_strong (T : V → V) (hz : T O = O)
    (ha : ∀ A B, T (A₊ A B) = A₊ (T A) (T B)) (hs : ∀ r A, T (Aₛ r A) = Aₛ r (T A))
    (K : TreeR QStar) (hK : ∀ A B, δ (R (T A)) (R (T B)) ≤ K * δ (R A) (R B)) (A : V) :
    OmegaHaarCompletionConverges o (fun n => eval (p3lCompressionExpr o b x ρ T (F n) (F n)) (R A)) (R (T A)) := by
  obtain ⟨B,hB⟩ := TreeR.archimedean K
  let r : QStar := natCast B
  have hr : (𝟘 : QStar) ≤ r := TOField.natCast_nonneg B
  have hKr : K ≤ TreeR.ofQ r := TreeR.le_of_lt hB
  apply (r73_haarConverges_iff_sqDist o _ _).2
  intro k
  let j := TreeN.succ k
  let l := omegaCylinderTraceModulus r j
  obtain ⟨N,hN⟩ := (r73_haarConverges_iff_sqDist o _ _).1 (p3h_pair_prefix_converges o b x ρ A) l
  obtain ⟨M,hM⟩ := (r73_haarConverges_iff_sqDist o _ _).1 (p3h_pair_prefix_converges o b x ρ (T A)) j
  refine ⟨N+M,fun n hn => ?_⟩
  have hnN := TreeN.le_trans (TreeN.le_add N M) hn
  have hNM : TreeN.PathLE M (N+M) := by
    rw [TreeN.add_comm N M]
    exact TreeN.le_add M N
  have hnM := TreeN.le_trans hNM hn
  have h1 := TreeR.mul_le_mul_of_nonneg_left (r73_sqDist_nonneg o (R A) (P (F n) (R A))) hKr
  rw [mul_comm (δ (R A) (P (F n) (R A))) K,mul_comm (δ (R A) (P (F n) (R A))) (TreeR.ofQ r)] at h1
  have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ hr) (hN n hnN)
  rw [← TreeR.ofQ_mul] at h2
  have h3 := omegaCylinderTraceModulus_bound r hr j l (TreeN.le_refl l)
  have h4 : eps (K := QStar) j * eps j ≤ eps j := by
    have hh := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) j) (eps_le_one (K := QStar) j)
    rw [mul_one] at hh
    exact hh
  have hfirst := TreeR.le_trans h1 (TreeR.le_trans h2 (TreeR.ofQ_le_ofQ (TOField.le_trans h3 h4)))
  rw [p3l_eval_prefix_compression o b x ρ T hz ha hs]
  apply TreeR.le_trans (p3l_compression_error_bound o b x ρ T K hK n A)
  have hsum := TreeR.add_le_add hfirst (hM n hnM)
  rw [← TreeR.ofQ_add,show eps (K := QStar) j + eps j = eps k from eps_succ_add k] at hsum
  exact hsum

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3lPairSum
#print axioms LocalStar.Rootless.p3l_pair_sum_realize
#print axioms LocalStar.Rootless.p3l_prefix_pair_sum
#print axioms LocalStar.Rootless.p3l_projection_add
#print axioms LocalStar.Rootless.p3lColumnExpr
#print axioms LocalStar.Rootless.p3l_eval_column
#print axioms LocalStar.Rootless.p3lCompressionExpr
#print axioms LocalStar.Rootless.p3l_eval_compression
#print axioms LocalStar.Rootless.p3l_eval_prefix_compression
#print axioms LocalStar.Rootless.p3l_compression_error_bound
#print axioms LocalStar.Rootless.p3l_compression_strong
