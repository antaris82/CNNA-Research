import Bridge.EdgeCStar.OmegaEdgeRealOnto
import Bridge.EdgeCStar.OmegaEdgeRealRank
import Mathlib.Analysis.Normed.Lp.lpHolder
-- CL-23 (claim afdbe38691664ecdaa90a8572f61037e): accepted candidate file candidates/CL-23/750b3db12c094864b6c10e8707029dcc/OmegaEdgeComplex.lean, body verbatim; integrated as comparison module Bridge.EdgeCStar.OmegaEdgeComplex.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy

namespace CNNAComparison
noncomputable section

abbrev OmegaComplexHilbert := lp (fun _ : OmegaRealEdge => ℂ) 2
local notation "V" => OmegaRealHilbert
local notation "W" => OmegaComplexHilbert
local notation "A" => V →L[ℝ] V
local notation "D" => W →L[ℂ] W

def lpRe : W →L[ℝ] V :=
    lp.mapCLM 2 (fun _ => Complex.reCLM) zero_le_one
      (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
        rw [one_mul, Complex.reCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm z))

def lpIm : W →L[ℝ] V :=
    lp.mapCLM 2 (fun _ => Complex.imCLM) zero_le_one
      (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
        rw [one_mul, Complex.imCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_im_le_norm z))

def omegaComplexInclude : V →L[ℝ] W :=
    lp.mapCLM 2 (fun _ => Complex.ofRealCLM) zero_le_one
      (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
        rw [one_mul, Complex.ofRealCLM_apply, Complex.norm_real]))

local notation "ιR" => omegaComplexInclude

private theorem lpRe_apply (z : W) (i : OmegaRealEdge) : lpRe z i = (z i).re := rfl
private theorem lpIm_apply (z : W) (i : OmegaRealEdge) : lpIm z i = (z i).im := rfl
theorem omega_complex_include_apply (z : V) (i : OmegaRealEdge) :
    ιR z i = (z i : ℂ) := rfl

theorem omega_complex_injective : Function.Injective ιR := by
    intro x y he
    apply lp.ext
    funext i
    exact Complex.ofReal_injective (congrArg (fun z : W => z i) he)

theorem lpRe_include (x : V) : lpRe (ιR x) = x := by
    apply lp.ext
    funext i
    rw [lpRe_apply, omega_complex_include_apply, Complex.ofReal_re]

theorem lpIm_include (x : V) : lpIm (ιR x) = 0 := by
    apply lp.ext
    funext i
    rw [lpIm_apply, omega_complex_include_apply, Complex.ofReal_im]
    rfl

theorem omega_complex_split (z : W) : ιR (lpRe z) + Complex.I • ιR (lpIm z) = z := by
    apply lp.ext
    funext i
    change ιR (lpRe z) i + Complex.I * ιR (lpIm z) i = z i
    rw [omega_complex_include_apply, omega_complex_include_apply, lpRe_apply, lpIm_apply, mul_comm]
    exact Complex.re_add_im (z i)

theorem lpRe_smul (c : ℂ) (z : W) :
    lpRe (c • z) = c.re • lpRe z - c.im • lpIm z := by
    apply lp.ext
    funext i
    change (c * z i).re = c.re * lpRe z i - c.im * lpIm z i
    rw [lpRe_apply, lpIm_apply, Complex.mul_re]

theorem lpIm_smul (c : ℂ) (z : W) :
    lpIm (c • z) = c.re • lpIm z + c.im • lpRe z := by
    apply lp.ext
    funext i
    change (c * z i).im = c.re * lpIm z i + c.im * lpRe z i
    rw [lpRe_apply, lpIm_apply, Complex.mul_im, add_comm]

private def liftBound (T : A) : W →L[ℝ] W :=
    (omegaComplexInclude.comp (T.comp lpRe)) + (Complex.I • (omegaComplexInclude.comp (T.comp lpIm)))

def omegaComplexLift (T : A) : D :=
    LinearMap.mkContinuous
      { toFun := liftBound T
        map_add' := map_add (liftBound T)
        map_smul' := by
          intro c z
          change liftBound T (c • z) = c • liftBound T z
          unfold liftBound
          change ιR (T (lpRe (c • z))) + Complex.I • ιR (T (lpIm (c • z))) =
            c • (ιR (T (lpRe z)) + Complex.I • ιR (T (lpIm z)))
          rw [lpRe_smul, lpIm_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
            map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
          apply lp.ext
          funext i
          change ((c.re : ℂ) * ιR (T (lpRe z)) i - (c.im : ℂ) * ιR (T (lpIm z)) i) +
            Complex.I * ((c.re : ℂ) * ιR (T (lpIm z)) i + (c.im : ℂ) * ιR (T (lpRe z)) i) =
            c * (ιR (T (lpRe z)) i + Complex.I * ιR (T (lpIm z)) i)
          conv_rhs => rw [← Complex.re_add_im c]
          ring_nf
          rw [Complex.I_sq]
          ring }
      ‖liftBound T‖ (fun z => (liftBound T).le_opNorm z)

theorem omega_complex_lift_on_real (T : A) (x : V) :
    omegaComplexLift T (ιR x) = ιR (T x) := by
    change ιR (T (lpRe (ιR x))) + Complex.I • ιR (T (lpIm (ιR x))) = _
    rw [lpRe_include, lpIm_include, map_zero, map_zero, smul_zero, add_zero]

theorem omega_complex_map_eq_of_real (T U : D)
    (h : ∀ x : V, T (ιR x) = U (ιR x)) : T = U := by
    apply ContinuousLinearMap.ext
    intro z
    calc
      T z = T (ιR (lpRe z) + Complex.I • ιR (lpIm z)) := congrArg T (omega_complex_split z).symm
      _ = U (ιR (lpRe z) + Complex.I • ιR (lpIm z)) := by
        rw [map_add, map_smul, map_add, map_smul, h, h]
      _ = U z := congrArg U (omega_complex_split z)

theorem omega_complex_lift_mul (T U : A) :
    omegaComplexLift (T*U) = omegaComplexLift T * omegaComplexLift U := by
    apply omega_complex_map_eq_of_real
    intro x
    change omegaComplexLift (T*U) (ιR x) = omegaComplexLift T (omegaComplexLift U (ιR x))
    rw [omega_complex_lift_on_real, omega_complex_lift_on_real, omega_complex_lift_on_real]
    rfl

theorem omega_complex_include_pair (a b : V) :
    @inner ℂ W _ (ιR a) (ιR b) = (@inner ℝ V _ a b : ℂ) := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    rw [omega_complex_include_apply, omega_complex_include_apply]
    have hreal (s t : ℝ) : @inner ℂ ℂ _ s t = (@inner ℝ ℝ _ s t : ℂ) := by
        change (t : ℂ) * (star (s : ℂ)) = ((t * s : ℝ) : ℂ)
        rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    exact hreal (a i) (b i)

theorem omega_complex_lift_adjoint (T : A) :
    star (omegaComplexLift T) = omegaComplexLift (star T) := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [← omega_complex_split x, ← omega_complex_split y]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      omega_complex_lift_on_real, omega_complex_include_pair, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

def omegaComplexSector (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) : D :=
    omegaComplexLift (omegaRealSector p a)

theorem omega_complex_sector_adjoint (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    star (omegaComplexSector p a) = omegaComplexSector p a := by
    unfold omegaComplexSector
    rw [omega_complex_lift_adjoint, omega_real_sector_adjoint]

theorem omega_complex_commutant_scalar (p : OmegaNode TreeN.zero) (T : D)
    (ht : ∀ a, Commute T (omegaComplexSector p a)) :
    ∃ c : ℂ, T = c • (1 : D) := by
    let Tr : W →L[ℝ] W := T.restrictScalars ℝ
    let R : A := lpRe.comp (Tr.comp ιR)
    let I : A := lpIm.comp (Tr.comp ιR)
    have hsplit (x : V) : T (ιR x) = ιR (R x) + Complex.I • ιR (I x) :=
      (omega_complex_split (T (ιR x))).symm
    have hcomm (a : OmegaHaarAnchorIndex) (x : V) :
        T (ιR (omegaRealSector p a x)) = omegaComplexSector p a (T (ιR x)) := by
      rw [← omega_complex_lift_on_real]
      exact congrArg (fun f : D => f (ιR x)) (ht a).eq
    have hh (a : OmegaHaarAnchorIndex) (x : V) :
        T (ιR (omegaRealSector p a x)) =
          ιR (omegaRealSector p a (R x)) + Complex.I • ιR (omegaRealSector p a (I x)) := by
      rw [hcomm, hsplit x, map_add, map_smul]
      unfold omegaComplexSector
      rw [omega_complex_lift_on_real, omega_complex_lift_on_real]
    have hr (a : OmegaHaarAnchorIndex) : Commute R (omegaRealSector p a) := by
      apply ContinuousLinearMap.ext
      intro x
      change lpRe (T (ιR (omegaRealSector p a x))) = omegaRealSector p a (R x)
      rw [hh,map_add,lpRe_include,lpRe_smul,Complex.I_re,Complex.I_im,
        zero_smul,lpIm_include,smul_zero,sub_zero,add_zero]
    have hi (a : OmegaHaarAnchorIndex) : Commute I (omegaRealSector p a) := by
      apply ContinuousLinearMap.ext
      intro x
      change lpIm (T (ιR (omegaRealSector p a x))) = omegaRealSector p a (I x)
      rw [hh,map_add,lpIm_include,lpIm_smul,Complex.I_re,Complex.I_im,
        zero_smul,lpRe_include,one_smul,zero_add,zero_add]
    obtain ⟨r,hr⟩ := omega_real_commutant_scalar p R hr
    obtain ⟨s,hs⟩ := omega_real_commutant_scalar p I hi
    refine ⟨(r : ℂ) + Complex.I * (s : ℂ), omega_complex_map_eq_of_real _ _ ?_⟩
    intro x
    rw [hsplit,hr,hs]
    apply lp.ext
    funext i
    change ιR (r • x) i + Complex.I * ιR (s • x) i = ((r : ℂ) + Complex.I * (s : ℂ)) * ιR x i
    rw [omega_complex_include_apply, omega_complex_include_apply, omega_complex_include_apply]
    change ((r * x i : ℝ) : ℂ) + Complex.I * ((s*x i : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    ring

theorem omega_complex_sector_bicommutant (p : OmegaNode TreeN.zero) :
    Set.centralizer (Set.centralizer (Set.range (omegaComplexSector p))) = (Set.univ : Set D) := by
    apply Set.eq_univ_of_forall
    intro f g hg
    obtain ⟨r,rfl⟩ := omega_complex_commutant_scalar p g (fun a =>
      (hg _ (Set.mem_range_self a)).symm)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes r f

theorem omega_complex_lift_sub (T U : A) :
    omegaComplexLift (T-U) = omegaComplexLift T - omegaComplexLift U := by
    apply omega_complex_map_eq_of_real
    intro x
    change omegaComplexLift (T-U) (ιR x) = omegaComplexLift T (ιR x) - omegaComplexLift U (ιR x)
    rw [omega_complex_lift_on_real, omega_complex_lift_on_real, omega_complex_lift_on_real]
    change ιR (T x - U x) = _
    rw [map_sub]

theorem omega_complex_lift_compact (T : A) (h : IsCompactOperator (T : V → V)) :
    IsCompactOperator (omegaComplexLift T : W → W) := by
    have hR := (h.comp_clm lpRe).clm_comp omegaComplexInclude
    have hI := ((h.comp_clm lpIm).clm_comp omegaComplexInclude).smul Complex.I
    exact hR.add hI

theorem omega_complex_sector_commutator_compact (p : OmegaNode TreeN.zero) (a b : OmegaHaarAnchorIndex) :
    IsCompactOperator ((omegaComplexSector p a * omegaComplexSector p b -
      omegaComplexSector p b * omegaComplexSector p a : D) : W → W) := by
    unfold omegaComplexSector
    rw [← omega_complex_lift_mul, ← omega_complex_lift_mul, ← omega_complex_lift_sub]
    exact omega_complex_lift_compact _ (omega_real_commutator_compact p a b)

def omegaComplexSectorAlgebra (p : OmegaNode TreeN.zero) : Subalgebra ℂ D :=
    Algebra.adjoin ℂ (Set.range (omegaComplexSector p))

theorem omega_complex_normClosure_commutator_compact (p : OmegaNode TreeN.zero) (f g : D)
    (hf : f ∈ closure (omegaComplexSectorAlgebra p : Set D))
    (hg : g ∈ closure (omegaComplexSectorAlgebra p : Set D)) :
    IsCompactOperator ((f*g-g*f : D) : W → W) :=
    sector_normClosure_compact_commutator (omegaComplexSector p)
      (omega_complex_sector_commutator_compact p) f g hf hg

theorem omega_complex_sectorAlgebra_star (p : OmegaNode TreeN.zero) (f : D)
    (hf : f ∈ omegaComplexSectorAlgebra p) : star f ∈ omegaComplexSectorAlgebra p := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
        obtain ⟨a,rfl⟩ := hf
        rw [omega_complex_sector_adjoint]
        exact Algebra.subset_adjoin (Set.mem_range_self a)
    | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
        exact (omegaComplexSectorAlgebra p).algebraMap_mem _
    | add f g _ _ hf hg =>
        rw [star_add]
        exact add_mem hf hg
    | mul f g _ _ hf hg =>
        rw [star_mul]
        exact mul_mem hg hf

end
end CNNAComparison
