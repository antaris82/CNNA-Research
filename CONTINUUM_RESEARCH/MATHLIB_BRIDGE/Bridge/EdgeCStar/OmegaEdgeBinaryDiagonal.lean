import Bridge.EdgeCStar.OmegaEdgeComplex
import Phase3_0104.BinaryAtoms
-- CL-23 (claim afdbe38691664ecdaa90a8572f61037e): accepted candidate file candidates/CL-23/750b3db12c094864b6c10e8707029dcc/OmegaEdgeBinaryDiagonal.lean, body verbatim; integrated as comparison module Bridge.EdgeCStar.OmegaEdgeBinaryDiagonal.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy
open scoped InnerProductSpace

namespace CNNAComparison
noncomputable section

variable (p : OmegaNode TreeN.zero)
local notation "W" => OmegaComplexHilbert
local notation "D" => W →L[ℂ] W
local notation "Q" => R248Word TreeN.zero
local notation "ρ" => omegaRealEmbed p
local notation "ιR" => omegaComplexInclude
local notation "P" => omegaComplexSector p
local notation "rP" => omegaRealSector p
local notation "d" => r249Deep p TreeN.zero TreeN.zero

def omegaComplexBinaryMode (w : Q) : W := ιR (ρ (p3daBinaryMode p w))

def omegaComplexBinaryShell (w : Q) : D :=
    P (d w) - P (d (p3daBinaryChild :: w)) - P (d (cnnaBinaryOne :: w))

theorem omega_complex_binary_modes_orthonormal : Orthonormal ℂ (omegaComplexBinaryMode p) := by
    classical
    rw [orthonormal_iff_ite]
    intro u v
    unfold omegaComplexBinaryMode
    rw [omega_complex_include_pair, ← omega_real_embed_pair]
    by_cases h : u = v
    · subst v
      rw [ite_eq_left rfl, p3da_binary_mode_unit, real_one, Complex.ofReal_one]
    · rw [ite_eq_right h, p3da_binary_mode_orth p u v h, real_zero, Complex.ofReal_zero]

private theorem real_shell_intertwine (w : Q) (x : OmegaHaarNamedEnergyCompletion p) :
    (rP (d w) - rP (d (p3daBinaryChild::w)) - rP (d (cnnaBinaryOne::w))) (ρ x)
      = ρ (cnnaBinaryShell p w x) := by
    change rP (d w) (ρ x) - rP (d (p3daBinaryChild::w)) (ρ x) - rP (d (cnnaBinaryOne::w)) (ρ x) = _
    rw [omega_real_sector_apply, omega_real_sector_apply, omega_real_sector_apply]
    unfold cnnaBinaryShell
    rw [omega_real_embed_difference, omega_real_embed_difference]

theorem omega_complex_binary_shell_rankOne (w : Q) :
    omegaComplexBinaryShell p w =
      InnerProductSpace.rankOne ℂ (omegaComplexBinaryMode p w) (omegaComplexBinaryMode p w) := by
    apply omega_complex_map_eq_of_real
    intro x
    obtain ⟨y,rfl⟩ := omega_real_embed_surjective p x
    unfold omegaComplexBinaryShell omegaComplexSector omegaComplexBinaryMode
    rw [← omega_complex_lift_sub, ← omega_complex_lift_sub, omega_complex_lift_on_real,
      real_shell_intertwine, cnna_binary_shell_rank_one, omega_real_embed_scale,
      map_smul, InnerProductSpace.rankOne_apply, omega_complex_include_pair,
      ← omega_real_embed_pair, omegaHaarCompletion_pair_comm]
    rfl

theorem omega_complex_binary_shells_total (z : W)
    (hz : ∀ w : Q, omegaComplexBinaryShell p w z = 0) : P (r249Base p TreeN.zero) z = 0 := by
    have hh (T : OmegaRealHilbert →L[ℝ] OmegaRealHilbert) :
        omegaComplexLift T z = ιR (T (lpRe z)) + Complex.I • ιR (T (lpIm z)) := rfl
    obtain ⟨x,hx⟩ := omega_real_embed_surjective p (lpRe z)
    obtain ⟨y,hy⟩ := omega_real_embed_surjective p (lpIm z)
    have hsplit (w : Q) : ιR (ρ (cnnaBinaryShell p w x)) +
        Complex.I • ιR (ρ (cnnaBinaryShell p w y)) = 0 := by
        have h := hz w
        unfold omegaComplexBinaryShell omegaComplexSector at h
        rw [← omega_complex_lift_sub, ← omega_complex_lift_sub, hh, ← hx, ← hy,
          real_shell_intertwine, real_shell_intertwine] at h
        exact h
    have hhx : ∀ w : Q, cnnaBinaryShell p w x = omegaHaarCompletion_zero p := by
        intro w
        apply omega_real_embed_injective p
        rw [omega_real_embed_zero]
        have he := congrArg lpRe (hsplit w)
        rw [map_add, lpRe_include, lpRe_smul, Complex.I_re, Complex.I_im, zero_smul,
          lpIm_include, smul_zero, sub_zero, add_zero, map_zero] at he
        exact he
    have hhy : ∀ w : Q, cnnaBinaryShell p w y = omegaHaarCompletion_zero p := by
        intro w
        apply omega_real_embed_injective p
        rw [omega_real_embed_zero]
        have he := congrArg lpIm (hsplit w)
        rw [map_add, lpIm_include, lpIm_smul, Complex.I_re, Complex.I_im, zero_smul,
          lpRe_include, one_smul, zero_add, zero_add, map_zero] at he
        exact he
    unfold omegaComplexSector
    rw [hh, ← hx, ← hy, omega_real_sector_apply, omega_real_sector_apply,
      cnna_binary_shells_exhaust p x hhx, cnna_binary_shells_exhaust p y hhy,
      omega_real_embed_zero, map_zero, smul_zero, add_zero]

end
end CNNAComparison
