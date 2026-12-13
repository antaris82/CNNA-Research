import Phase3_0004.ChainGeometry
import Phase3_0008.PairSpace
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G548HaarCompletionDiagonal
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G559HaarCommutatorSkew
import Phase3_0009.PairMasks
import Phase3_0008.PairSpaceLaws
import Phase3_0007.ChainCoordinates
import Phase3_0007.SquareSeries
import Phase3_0007.PairedSeries
import Phase3_0006.NamedSeries
import Phase3_0006.ChainHilbert
import Phase3_0003.LimitGeometry
import Phase3_0002.Independence
import Rootless_Global.G0j40PinnedRealEnergyAlgebra
import ConsolidatedR73.HilbertBridges
import Foundation.RealListSums

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "Q" => p3dProjector o b (x::ρ)
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "P" => (fun n => p3gFiniteProjection o b (x::ρ) (p3gPrefix n))
local notation "M" => p3iPairMask o b x ρ

theorem p3i_mask_partial_eq_projection (D : P3gBlockData) (n m : TreeN) (hn : TreeN.PathLE n (p3gTwice m)) :
    p3gBlockPartial o b (x::ρ) (p3iBlockMask D (p3iCutMask n)) m = P n (p3gBlockLimit o b x ρ D) := by
  apply omegaHaarCompletion_pair_ext o
  intro Z
  unfold p3gBlockPartial p3gPartial p3gFiniteProjection
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  let f := fun i => p3gStreamCoeff (p3iBlockMask D (p3iCutMask n)).streams i * omegaHaarCompletion_pair o Z (e i)
  change SComplex.sumRL (p3gPrefix (p3gTwice m)) f = _
  have hs : ∀ i, InL i (p3gPrefix n) → InL i (p3gPrefix (p3gTwice m)) := fun i hi =>
    (p3g_prefix_mem _ _).mpr (TreeN.lt_of_lt_of_le ((p3g_prefix_mem _ _).mp hi) hn)
  have hz : ∀ i, InL i (p3gPrefix (p3gTwice m)) → ¬ InL i (p3gPrefix n) → f i = 𝟘 := by
    intro i hi hno
    have hl : ¬ TreeN.PathLT i n := fun h => hno ((p3g_prefix_mem _ _).mpr h)
    unfold f
    change p3gStreamCoeff (p3iMaskStreams D.streams (p3iCutMask n)) i * _ = 𝟘
    rw [p3i_mask_coeff]
    unfold p3iCutMask
    rw [decide_eq_false hl]
    exact zero_mul _
  rw [← SComplex.sumRL_sub_carrier (p3g_prefix_nodup n) (p3g_prefix_nodup (p3gTwice m)) hs hz]
  apply SComplex.sumRL_congr
  intro i hi
  unfold f
  change p3gStreamCoeff (p3iMaskStreams D.streams (p3iCutMask n)) i * _ = _
  rw [p3i_mask_coeff,p3g_block_limit_coefficient]
  unfold p3iCutMask
  rw [decide_eq_true ((p3g_prefix_mem _ _).mp hi)]; rfl

theorem p3i_pair_mask_realizes_projection (n : TreeN) (A : H) : R (M (p3iCutMask n) A) = P n (R A) := by
  induction A using Quotient.ind with
  | _ D =>
    change p3gBlockLimit o b x ρ (p3iBlockMask D (p3iCutMask n)) = P n (p3gBlockLimit o b x ρ D)
    apply omegaHaarCompletion_limit_unique o _ _ _ (p3g_block_limit_converges o b x ρ (p3iBlockMask D (p3iCutMask n)))
    apply p3c_eventual_constant_converges o _ _ n
    intro m hm
    exact p3i_mask_partial_eq_projection o b x ρ D n m (TreeN.le_trans hm (p3g_le_twice m))

theorem p3i_stage_is_coordinate_projection (n : TreeN) (A : H) : Q n (R A) = P n (R A) :=
  (p3i_stage_realizes_cut o b x ρ n A).trans (p3i_pair_mask_realizes_projection o b x ρ n A)

def p3iPairJTruncated (n : TreeN) (A : H) : H := M (p3iCutMask (p3gTwice n)) (J A)

theorem p3i_even_cut_J_comm (n : TreeN) (A : H) : J (M (p3iCutMask (p3gTwice n)) A) = p3iPairJTruncated o b x ρ n A :=
  p3i_mask_commutes_J o b x ρ _ (p3i_even_cut_mask n) A

theorem p3i_J_truncated_converges (A : H) : OmegaHaarCompletionConverges o
    (fun n => R (p3iPairJTruncated o b x ρ n A)) (R (J A)) := by
  have he : (fun n => R (p3iPairJTruncated o b x ρ n A)) = fun n => P (p3gTwice n) (R (J A)) := by
    funext n
    exact p3i_pair_mask_realizes_projection o b x ρ (p3gTwice n) (J A)
  rw [he]
  exact p3h_pair_prefix_converges o b x ρ (J A)

theorem p3i_J_truncated_error (n : TreeN) (A : H) :
    r73HaarSqDist o (R (J A)) (R (p3iPairJTruncated o b x ρ n A)) =
      r73HaarSqDist o (R A) (Q (p3gTwice n) (R A)) := by
  let B := M (p3iCutMask (p3gTwice n)) A
  have he : p3iPairJTruncated o b x ρ n A = J B := (p3i_even_cut_J_comm o b x ρ n A).symm
  rw [he,p3i_stage_realizes_cut]
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right]
  change p3hPairE o b x ρ (J A) (J A) + -p3hPairE o b x ρ (J B) (J A) +
      -(p3hPairE o b x ρ (J A) (J B) + -p3hPairE o b x ρ (J B) (J B)) = _
  rw [p3h_pair_J_isometry,p3h_pair_J_isometry,p3h_pair_J_isometry,p3h_pair_J_isometry]; rfl

theorem p3i_J_truncated_upper (n : TreeN) (A : H) :
    r73HaarSqDist o (R (J A)) (R (p3iPairJTruncated o b x ρ n A)) ≤ omegaHaarCompletion_pair o (R A) (R A) := by
  rw [p3i_J_truncated_error,p3i_stage_is_coordinate_projection]
  let B := P (p3gTwice n) (R A)
  let D := omegaHaarCompletion_difference o (R A) B
  have h := p3g_finite_projection_pythagoras o b x ρ (p3gPrefix (p3gTwice n)) (p3g_prefix_nodup _) (R A)
  change omegaHaarCompletion_pair o (R A) (R A) = omegaHaarCompletion_pair o B B + omegaHaarCompletion_pair o D D at h
  have hh := TreeR.add_le_add_right (omegaHaarCompletion_pair o D D) (omegaHaarCompletion_pair_nonneg o B)
  rw [zero_add,← h] at hh
  change omegaHaarCompletion_energy o D ≤ _
  rw [← omegaHaarCompletion_pair_self]
  exact hh

end

def p3iOneStreams : P3gStreams := ⟨fun _ => constSeq 𝟙,fun _ => constSeq 𝟙⟩

theorem p3i_one_stream_coeff (i : TreeN) : p3gStreamCoeff p3iOneStreams i = 𝟙 := by
  unfold p3gStreamCoeff p3gStreamName
  cases h : (p3gPairAddress i).2 <;> rfl

def p3iPulseStreams (i : TreeN) : P3gStreams := p3iMaskStreams p3iOneStreams (fun j => decide (j = i))

theorem p3i_pulse_coeff (i j : TreeN) : p3gStreamCoeff (p3iPulseStreams i) j = TreeR.ofQ (pt i j) := by
  unfold p3iPulseStreams
  rw [p3i_mask_coeff,p3i_one_stream_coeff]
  by_cases h : j = i
  · subst j; rw [pt_self,TreeR.ofQ_one,decide_eq_true rfl]; rfl
  · rw [pt_ne h,TreeR.ofQ_zero,decide_eq_false h]; rfl

theorem p3i_pulse_square (i n : TreeN) (h : TreeN.PathLT i (p3gTwice n)) :
    p3gSquareSum (p3gStreamCoeff (p3iPulseStreams i)) (p3gTwice n) = 𝟙 := by
  unfold p3gSquareSum
  calc
    _ = SComplex.sumRL (p3gPrefix (p3gTwice n)) (fun j => TreeR.ofQ (pt i j) * 𝟙) := by
      apply SComplex.sumRL_congr
      intro j hj
      rw [p3i_pulse_coeff]
      by_cases hji : j = i
      · subst j; rw [pt_self,TreeR.ofQ_one]
      · rw [pt_ne hji,TreeR.ofQ_zero,zero_mul,zero_mul]
    _ = 𝟙 := SComplex.sumRL_pt_mem (p3g_prefix_nodup _) ((p3g_prefix_mem _ _).mpr h) _

def p3iPulse (i : TreeN) : P3gBlockData := ⟨p3iPulseStreams i,fun _ => TreeN.succ i,by
  intro k n m hn hm
  have h1 := TreeN.lt_of_lt_of_le (TreeN.lt_of_succ_le hn) (p3g_le_twice n)
  have h2 := TreeN.lt_of_lt_of_le (TreeN.lt_of_succ_le (TreeN.le_trans hn hm)) (p3g_le_twice m)
  rw [p3i_pulse_square i m h2,p3i_pulse_square i n h1,add_neg_cancel,← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)⟩

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "Z" => p3hPairZero o b x ρ

def p3iPairUnit (i : TreeN) : H := p3hPairClass o b x ρ (p3iPulse i)

theorem p3i_pair_unit_realize (i : TreeN) : R (p3iPairUnit o b x ρ i) = e i := by
  change p3gBlockLimit o b x ρ (p3iPulse i) = e i
  apply omegaHaarCompletion_limit_unique o _ _ _ (p3g_block_limit_converges o b x ρ (p3iPulse i))
  apply p3c_eventual_constant_converges o _ _ (TreeN.succ i)
  intro n hn
  apply omegaHaarCompletion_pair_ext o
  intro X
  unfold p3gBlockPartial p3gPartial
  rw [p3b_finite_linear_sum_pair]
  calc
    _ = SComplex.sumRL (p3gPrefix (p3gTwice n)) (fun j => TreeR.ofQ (pt i j) * omegaHaarCompletion_pair o X (e i)) := by
      apply SComplex.sumRL_congr
      intro j hj
      change p3gStreamCoeff (p3iPulseStreams i) j * _ = _
      rw [p3i_pulse_coeff]
      by_cases hji : j = i
      · subst j; rfl
      · rw [pt_ne hji,TreeR.ofQ_zero,zero_mul,zero_mul]
    _ = _ := SComplex.sumRL_pt_mem (p3g_prefix_nodup _) ((p3g_prefix_mem _ _).mpr (TreeN.lt_of_lt_of_le (TreeN.lt_of_succ_le hn) (p3g_le_twice n))) _

theorem p3i_pair_unit_energy (i : TreeN) : p3hPairE o b x ρ (p3iPairUnit o b x ρ i) (p3iPairUnit o b x ρ i) = 𝟙 := by
  unfold p3hPairE
  rw [p3i_pair_unit_realize]
  exact p3f_unit_increment_self o b x ρ i

theorem p3i_pair_unit_J_odd (n : TreeN) : J (p3iPairUnit o b x ρ (p3gTwice n)) = p3iPairUnit o b x ρ (TreeN.succ (p3gTwice n)) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change p3iPairCoefficient o b x ρ (J (p3iPairUnit o b x ρ (p3gTwice n))) i = p3iPairCoefficient o b x ρ (p3iPairUnit o b x ρ (TreeN.succ (p3gTwice n))) i
  rcases p3i_index_cases i with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · rw [p3i_pair_J_even]
    unfold p3iPairCoefficient
    rw [p3i_pair_unit_realize,p3i_pair_unit_realize]
    have he : TreeN.succ (p3gTwice m) ≠ p3gTwice n := by
      intro h
      have hh := congrArg (fun i => (p3gPairAddress i).2) h
      rw [p3g_address_odd,p3g_address_even] at hh
      cases hh
    have ho : p3gTwice m ≠ TreeN.succ (p3gTwice n) := by
      intro h
      have hh := congrArg (fun i => (p3gPairAddress i).2) h
      rw [p3g_address_even,p3g_address_odd] at hh
      cases hh
    rw [p3f_unit_increment_pair_distinct o b (x::ρ) _ _ he,p3f_unit_increment_pair_distinct o b (x::ρ) _ _ ho,neg_zero]
  · rw [p3i_pair_J_odd]
    unfold p3iPairCoefficient
    rw [p3i_pair_unit_realize,p3i_pair_unit_realize]
    by_cases h : m = n
    · subst m; rw [p3f_unit_increment_self,p3f_unit_increment_self]
    · have h1 : p3gTwice m ≠ p3gTwice n := by
        intro hh; apply h
        have ha := congrArg (fun i => (p3gPairAddress i).1) hh
        rw [p3g_address_even,p3g_address_even] at ha
        exact ha
      have h2 : TreeN.succ (p3gTwice m) ≠ TreeN.succ (p3gTwice n) := by
        intro hh; apply h
        have ha := congrArg (fun i => (p3gPairAddress i).1) hh
        rw [p3g_address_odd,p3g_address_odd] at ha
        exact ha
      rw [p3f_unit_increment_pair_distinct o b (x::ρ) _ _ h1,p3f_unit_increment_pair_distinct o b (x::ρ) _ _ h2]

theorem p3i_J_truncated_norm_witness (n : TreeN) :
    r73HaarSqDist o (R (J (p3iPairUnit o b x ρ (p3gTwice n))))
      (R (p3iPairJTruncated o b x ρ n (p3iPairUnit o b x ρ (p3gTwice n)))) = 𝟙 := by
  rw [p3i_J_truncated_error,p3i_pair_unit_realize,p3f_unit_projector_killed o b (x::ρ) _ _ (TreeN.le_refl _)]
  unfold r73HaarSqDist
  have he : omegaHaarCompletion_difference o (e (p3gTwice n)) (omegaHaarCompletion_zero o) = e (p3gTwice n) := by
    apply omegaHaarCompletion_pair_ext o
    intro X
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  rw [he,← omegaHaarCompletion_pair_self,p3f_unit_increment_self]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3i_mask_partial_eq_projection
#print axioms LocalStar.Rootless.p3i_pair_mask_realizes_projection
#print axioms LocalStar.Rootless.p3i_stage_is_coordinate_projection
#print axioms LocalStar.Rootless.p3iPairJTruncated
#print axioms LocalStar.Rootless.p3i_even_cut_J_comm
#print axioms LocalStar.Rootless.p3i_J_truncated_converges
#print axioms LocalStar.Rootless.p3i_J_truncated_error
#print axioms LocalStar.Rootless.p3i_J_truncated_upper
#print axioms LocalStar.Rootless.p3iOneStreams
#print axioms LocalStar.Rootless.p3i_one_stream_coeff
#print axioms LocalStar.Rootless.p3iPulseStreams
#print axioms LocalStar.Rootless.p3i_pulse_coeff
#print axioms LocalStar.Rootless.p3i_pulse_square
#print axioms LocalStar.Rootless.p3iPulse
#print axioms LocalStar.Rootless.p3iPairUnit
#print axioms LocalStar.Rootless.p3i_pair_unit_realize
#print axioms LocalStar.Rootless.p3i_pair_unit_energy
#print axioms LocalStar.Rootless.p3i_pair_unit_J_odd
#print axioms LocalStar.Rootless.p3i_J_truncated_norm_witness
