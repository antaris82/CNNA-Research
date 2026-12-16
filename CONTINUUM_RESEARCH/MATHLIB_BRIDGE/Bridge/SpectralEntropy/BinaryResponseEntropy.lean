import Bridge.SpectralEntropy.PinchingWeights
import Bridge.SpectralEntropy.BinaryLevelZeta
import Bridge.ExactScalarPorts
import Bridge.FiniteIndexPort
import Bridge.InverseHaar.InverseHaarNativeBinding
import Phase3_0104.BinaryAtoms
import Mathlib.Analysis.InnerProductSpace.l2Space
-- CL-66 (claim bc370835ab1f4e8f9117824cddb5859a): accepted candidate BinaryResponseEntropy.lean, body verbatim; integrated as comparison module Bridge.SpectralEntropy.BinaryResponseEntropy.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.SpectralEntropy
open LocalStar LocalStar.Rootless Energy CSR CRing TField TOField
open Filter
open scoped BigOperators RealInnerProductSpace Topology
noncomputable section

abbrev BinaryLetter := Child (r248Arity TreeN.zero)
abbrev BinaryWord := R248Word TreeN.zero
abbrev Resp (o : OmegaNode TreeN.zero) := OmegaHaarNamedEnergyCompletion o

def binaryLetters : BinaryLetter ≃ Fin 2 where
  toFun := IndexPort.encode
  invFun := @IndexPort.decode (r248Arity TreeN.zero)
  left_inv := IndexPort.decode_encode
  right_inv := @IndexPort.encode_decode (r248Arity TreeN.zero)

local instance binaryLetterFintype : Fintype BinaryLetter := Fintype.ofEquiv _ binaryLetters.symm

theorem binaryLetter_card : Fintype.card BinaryLetter = 2 := by
  rw [Fintype.card_congr binaryLetters,Fintype.card_fin]

theorem depth_count_eq_length {A : Type} (w : Word A) : count (Word.depth w) = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => change count (Word.depth w) + 1 = w.length + 1; rw [ih]

def nativeWordRate (w : BinaryWord) : QStar :=
  omegaHaarEnergyRate (r248Arity TreeN.zero) (Word.depth w)

theorem binary_actual_rate (w : BinaryWord) :
    rationalValue (nativeWordRate w) = binaryListRate w := by
  rw [nativeWordRate, InverseHaar.native_rate, depth_count_eq_length]
  unfold InverseHaar.eig binaryListRate
  change ((2 : ℝ)-1) * (2 : ℝ)^w.length = _
  rw [show (2 : ℝ) - 1 = 1 by norm_num, _root_.one_mul]

theorem binary_actual_level_multiplicity (n : ℕ) :
    (Fintype.card (List.Vector BinaryLetter n) : ℝ) =
      rationalValue (r181HaarMultiplicity TreeN.one (path n)) := by
  rw [binary_level_count BinaryLetter binaryLetter_card, Nat.cast_pow, Nat.cast_ofNat,
    InverseHaar.native_multiplicity, count_path]
  unfold InverseHaar.eig
  change (2 : ℝ)^n = ((2 : ℝ)-1) * (2 : ℝ)^n
  rw [show (2 : ℝ) - 1 = 1 by norm_num, _root_.one_mul]

theorem binary_actual_zeta_two :
    HasSum (fun w : BinaryWord => ((rationalValue (nativeWordRate w))⁻¹)^2) 2 := by
  simpa only [binary_actual_rate] using binary_zeta_two_sum BinaryLetter binaryLetter_card

abbrev binaryModePot (w : BinaryWord) : FinPot (r248Arity TreeN.zero) :=
  r228BlockPot TreeN.zero w (r249Amplitude TreeN.zero p3daBinaryChild)

theorem binary_mode_pot_eigen (w : BinaryWord) :
    FinPot.Eqv (omegaHaarSpectralPot (binaryModePot w)) ((binaryModePot w).smul (nativeWordRate w)) :=
  omegaHaarSpectralPot_block (natCast_pos (TreeN.zero_lt_succ _)) w _
    (r249_amp_balanced TreeN.zero p3daBinaryChild)

theorem binary_mode_is_actual_lift (o : OmegaNode TreeN.zero) (w : BinaryWord) :
    r228Finite o (r249Base o TreeN.zero) (binaryModePot w) (omegaHaarWordPot_balanced _) =
      p3daBinaryMode o w := rfl

def binaryCoefficient (o : OmegaNode TreeN.zero) (U : Resp o) (w : BinaryWord) : ℝ :=
  realValue (omegaHaarCompletion_pair o U (p3daBinaryMode o w))

def binaryWeight (o : OmegaNode TreeN.zero) (U : Resp o) (w : BinaryWord) : ℝ :=
  (binaryCoefficient o U w)^2

theorem binary_shell_weight_actual (o : OmegaNode TreeN.zero) (U : Resp o) (w : BinaryWord) :
    realValue (omegaHaarCompletion_energy o (cnnaBinaryShell o w U)) = binaryWeight o U w := by
  rw [← omegaHaarCompletion_pair_self, cnna_binary_shell_rank_one o,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    p3da_binary_mode_unit, CSR.mul_one, real_mul]
  unfold binaryWeight binaryCoefficient
  rw [pow_two]

theorem binary_native_coefficient_action (o : OmegaNode TreeN.zero)
    (f : FinPot (r248Arity TreeN.zero)) (hf : OmegaHaarFiniteBalanced f) (w : BinaryWord) :
    binaryCoefficient o
      (r228Finite o (r249Base o TreeN.zero) (omegaHaarSpectralPot f) (omegaHaarSpectralPot_balanced f hf)) w =
      rationalValue (nativeWordRate w) * binaryCoefficient o (r228Finite o (r249Base o TreeN.zero) f hf) w := by
  let a := r249Base o TreeN.zero
  let g := binaryModePot w
  have hg : OmegaHaarFiniteBalanced g := omegaHaarWordPot_balanced _
  have he : p3daBinaryMode o w = r228Finite o a g hg := rfl
  unfold binaryCoefficient
  rw [he, r249_finite_pair o a (omegaHaarSpectralPot f) g (omegaHaarSpectralPot_balanced f hf) hg,
    r249_finite_pair o a f g hf hg]
  simp only [real_ofQ, ← rational_mul]
  apply congrArg rationalValue
  unfold omegaHaarFiniteEnergyPair
  rw [omegaHaarSpectralPot_symmetric (omegaHaarSpectralPot f) (binaryModePot w),
    omegaHaarWeightedPair_congr (FinPot.Eqv.refl _) (binary_mode_pot_eigen w),
    omegaHaarWeightedPair_comm (omegaHaarSpectralPot f) _,
    omegaHaarWeightedPair_smul_left, omegaHaarWeightedPair_comm (binaryModePot w) _]

theorem binary_native_weight_action (o : OmegaNode TreeN.zero)
    (f : FinPot (r248Arity TreeN.zero)) (hf : OmegaHaarFiniteBalanced f) (w : BinaryWord) :
    binaryWeight o
      (r228Finite o (r249Base o TreeN.zero) (omegaHaarSpectralPot f) (omegaHaarSpectralPot_balanced f hf)) w =
      (rationalValue (nativeWordRate w))^2 * binaryWeight o (r228Finite o (r249Base o TreeN.zero) f hf) w := by
  unfold binaryWeight
  rw [binary_native_coefficient_action, mul_pow]

structure BinaryRealization (o : OmegaNode TreeN.zero) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  basis : HilbertBasis BinaryWord ℝ E
  vector : Resp o → E
  pairing : ∀ U V,
    omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U →
    omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) V = V →
    inner ℝ (vector U) (vector V) = realValue (omegaHaarCompletion_pair o U V)
  mode_eq : ∀ w, basis w = vector (p3daBinaryMode o w)


theorem binary_images_orthonormal {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : Resp o → E)
    (hT : ∀ U V,
      omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U →
      omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) V = V →
      inner ℝ (T U) (T V) = realValue (omegaHaarCompletion_pair o U V)) :
    Orthonormal ℝ (fun w : BinaryWord => T (p3daBinaryMode o w)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [hT _ _ (p3da_binary_mode_fixed o i) (p3da_binary_mode_fixed o j)]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,p3da_binary_mode_unit,real_one]
  · rw [ite_eq_right h,p3da_binary_mode_orth o i j h,real_zero]

def binaryRealizationOfAnnihilatorLift {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (T : Resp o → E)
    (hT : ∀ U V,
      omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U →
      omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) V = V →
      inner ℝ (T U) (T V) = realValue (omegaHaarCompletion_pair o U V))
    (hLift : ∀ x : E, (∀ w : BinaryWord, inner ℝ x (T (p3daBinaryMode o w)) = 0) →
      ∃ U, omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U ∧ T U = x) :
    BinaryRealization o E := by
  have hon := binary_images_orthonormal T hT
  let K := Submodule.span ℝ (Set.range fun w : BinaryWord => T (p3daBinaryMode o w))
  have hk : Kᗮ = ⊥ := by
    apply _root_.le_antisymm ?_ bot_le
    intro x hx
    have hx' (w : BinaryWord) : inner ℝ x (T (p3daBinaryMode o w)) = 0 :=
      (Submodule.mem_orthogonal' K x).mp hx _ (Submodule.subset_span ⟨w,rfl⟩)
    obtain ⟨U,hU,hTU⟩ := hLift x hx'
    have hUzero : U = omegaHaarCompletion_zero o := by
      apply p3da_binary_modes_total o U hU
      intro w
      apply real_injective
      rw [← hT U _ hU (p3da_binary_mode_fixed o w), hTU,hx',real_zero]
    have hxzero : x = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← hTU, hT U U hU hU, hUzero,omegaHaarCompletion_pair_zero_right,real_zero]
    rw [hxzero]
    exact Submodule.zero_mem _
  let b := HilbertBasis.mkOfOrthogonalEqBot hon hk
  exact ⟨b,T,hT,fun w => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hon hk) w⟩

theorem binary_weights_hasSum {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : BinaryRealization o E) (U : Resp o)
    (hu : omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U) :
    HasSum (binaryWeight o U) (realValue (omegaHaarCompletion_energy o U)) := by
  have hh := H.basis.hasSum_inner_mul_inner (H.vector U) (H.vector U)
  rw [H.pairing U U hu hu, omegaHaarCompletion_pair_self] at hh
  refine hh.congr_fun (fun w => ?_)
  have h₁ := H.pairing U (p3daBinaryMode o w) hu (p3da_binary_mode_fixed o w)
  have h₂ := (real_inner_comm (H.vector U) (H.vector (p3daBinaryMode o w))).trans h₁
  rw [H.mode_eq w,h₁,h₂]
  exact pow_two _



theorem binary_off_diagonal_square_mass {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : BinaryRealization o E) (U : Resp o)
    (hu : omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U)
    (hunit : realValue (omegaHaarCompletion_energy o U) = 1) :
    HasSum (fun ij : {ij : BinaryWord × BinaryWord // ij.1 ≠ ij.2} =>
      (binaryCoefficient o U ij.val.1 * binaryCoefficient o U ij.val.2)^2)
      (1 - ∑' w, (binaryWeight o U w)^2) := by
  have hh := binary_weights_hasSum H U hu
  rw [hunit] at hh
  have h := off_diagonal_square_mass (binaryWeight o U) (fun _ => sq_nonneg _) hh
  refine h.congr_fun (fun ij => ?_)
  rw [mul_pow]
  rfl

theorem binary_native_second_moment {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : BinaryRealization o E) (f : FinPot (r248Arity TreeN.zero)) (hf : OmegaHaarFiniteBalanced f) :
    HasSum (fun w => binaryWeight o (r228Finite o (r249Base o TreeN.zero) f hf) w *
      (rationalValue (nativeWordRate w))^2)
      (realValue (omegaHaarCompletion_energy o
        (r228Finite o (r249Base o TreeN.zero) (omegaHaarSpectralPot f) (omegaHaarSpectralPot_balanced f hf)))) := by
  let g := omegaHaarSpectralPot f
  have hg := omegaHaarSpectralPot_balanced f hf
  have h := binary_weights_hasSum H (r228Finite o (r249Base o TreeN.zero) g hg)
    (r228_finite_fixed o (r249Base o TreeN.zero) g hg)
  refine h.congr_fun (fun w => ?_)
  rw [binary_native_weight_action, _root_.mul_comm]


theorem binary_native_second_moment_rational {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : BinaryRealization o E) (f : FinPot (r248Arity TreeN.zero)) (hf : OmegaHaarFiniteBalanced f) :
    HasSum (fun w => binaryWeight o (r228Finite o (r249Base o TreeN.zero) f hf) w *
      (rationalValue (nativeWordRate w))^2)
      (rationalValue (omegaHaarFiniteEnergyPair (omegaHaarSpectralPot f) (omegaHaarSpectralPot f))) := by
  rw [← real_ofQ, ← r249_finite_energy o (r249Base o TreeN.zero) (omegaHaarSpectralPot f)
    (omegaHaarSpectralPot_balanced f hf)]
  exact binary_native_second_moment H f hf

theorem binary_entropy_tail {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : BinaryRealization o E) (U : Resp o)
    (hu : omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U)
    (hunit : realValue (omegaHaarCompletion_energy o U) = 1)
    (hm : Summable (fun w => binaryWeight o U w * (rationalValue (nativeWordRate w))^2))
    (L : ℝ) (hL : 0 < L) (S : Finset BinaryWord)
    (hS : ∀ w, w ∈ S ↔ rationalValue (nativeWordRate w) ≤ L) :
    0 ≤ (∑' w, Real.negMulLog (binaryWeight o U w))
      - ∑ w ∈ S, Real.negMulLog (binaryWeight o U w) ∧
    (∑' w, Real.negMulLog (binaryWeight o U w))
      - (∑ w ∈ S, Real.negMulLog (binaryWeight o U w)) ≤
      (2/L) * (∑' w, binaryWeight o U w * (rationalValue (nativeWordRate w))^2) + 2/L^2 := by
  have hp (w) : 0 ≤ binaryWeight o U w := sq_nonneg _
  have hn := binary_weights_hasSum H U hu
  rw [hunit] at hn
  have hv (w) : binaryWeight o U w ≤ 1 := hn.tsum_eq ▸ hn.summable.le_tsum w (fun z _ => hp z)
  have ha (w) : 1 ≤ rationalValue (nativeWordRate w) := by
    rw [binary_actual_rate]; exact binaryListRate_ge_one w
  have h := finite_entropy_error (binaryWeight o U) (fun w => rationalValue (nativeWordRate w))
    hp hv ha hm binary_actual_zeta_two.summable L hL S hS
  rw [binary_actual_zeta_two.tsum_eq] at h
  exact ⟨h.1, h.2.trans_eq (by ring)⟩


def binaryPrefix (N : ℕ) : Finset BinaryWord :=
  binaryListPrefix BinaryLetter N

theorem mem_binaryPrefix_rate (N : ℕ) (w : BinaryWord) :
    w ∈ binaryPrefix N ↔ rationalValue (nativeWordRate w) ≤ (2 : ℝ)^N := by
  rw [binaryPrefix, mem_binaryListPrefix, binary_actual_rate,binaryListRate]
  exact ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).le_iff_le).symm

theorem binary_depth_entropy_approx {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : BinaryRealization o E) (U : Resp o)
    (hu : omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U)
    (hunit : realValue (omegaHaarCompletion_energy o U) = 1)
    (hm : Summable (fun w => binaryWeight o U w * (rationalValue (nativeWordRate w))^2))
    (N : ℕ) :
    0 ≤ (∑' w, Real.negMulLog (binaryWeight o U w))
      - ∑ w ∈ binaryPrefix N, Real.negMulLog (binaryWeight o U w) ∧
    (∑' w, Real.negMulLog (binaryWeight o U w))
      - (∑ w ∈ binaryPrefix N, Real.negMulLog (binaryWeight o U w)) ≤
      (2/(2 : ℝ)^N) * (∑' w, binaryWeight o U w * (rationalValue (nativeWordRate w))^2) + 2/((2 : ℝ)^N)^2 :=
  binary_entropy_tail H U hu hunit hm _ (pow_pos (by norm_num) _) (binaryPrefix N) (mem_binaryPrefix_rate N)


theorem binary_depth_entropy_converges {o : OmegaNode TreeN.zero} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : BinaryRealization o E) (U : Resp o)
    (hu : omegaHaarCompletion_reminimize o (r249Base o TreeN.zero) U = U)
    (hunit : realValue (omegaHaarCompletion_energy o U) = 1)
    (hm : Summable (fun w => binaryWeight o U w * (rationalValue (nativeWordRate w))^2)) :
    Tendsto (fun N => ∑ w ∈ binaryPrefix N, Real.negMulLog (binaryWeight o U w)) atTop
      (𝓝 (∑' w, Real.negMulLog (binaryWeight o U w))) :=
  converge_of_binary_error _ _ _ (binary_depth_entropy_approx H U hu hunit hm)

end
end CNNAComparison.SpectralEntropy
