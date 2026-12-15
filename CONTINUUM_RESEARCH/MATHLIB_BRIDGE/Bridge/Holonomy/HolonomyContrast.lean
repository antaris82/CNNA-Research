import Bridge.Holonomy.HolonomyReference
import Mathlib.Analysis.Complex.Basic
-- CL-39 (claim 3ab7a935d9544b1c86d84ce981d1ef16): accepted candidate HolonomyContrast.lean, body verbatim; integrated as comparison module Bridge.Holonomy.HolonomyContrast.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy

namespace CNNAComparison

noncomputable section

def holonomyPhase (q : r173RotationCoord) : ℂ := ⟨realValue q.1, realValue q.2⟩

theorem holonomy_phase_normSq (q : r173RotationCoord) (hq : r173RotationUnit q) :
    Complex.normSq (holonomyPhase q) = 1 := by
    have h := congrArg realValue hq
    change realValue (q.1*q.1+q.2*q.2) = realValue 𝟙 at h
    rw [real_add, real_mul, real_mul, real_one] at h
    exact h

def holonomyPhaseTransport (z : ℂ) (u : ℂ × ℂ) : ℂ × ℂ := (z*u.1,u.2)

theorem holonomy_transport_commutes_J (z : ℂ) (u : ℂ × ℂ) :
    holonomyPhaseTransport z (Complex.I*u.1,Complex.I*u.2) =
      let w := holonomyPhaseTransport z u
      (Complex.I*w.1,Complex.I*w.2) := by
    apply Prod.ext
    · change z * (Complex.I * u.1) = Complex.I * (z*u.1)
      ring
    · rfl

theorem holonomy_transport_fixed_reference (z w : ℂ) :
    holonomyPhaseTransport z (0,w) = (0,w) := by
    unfold holonomyPhaseTransport
    rw [mul_zero]

def holonomyBalancedPacket : ℂ × ℂ :=
    ((Real.sqrt 2 : ℂ)⁻¹,(Real.sqrt 2 : ℂ)⁻¹)

def holonomyPacketPair (u v : ℂ × ℂ) : ℂ :=
    star u.1 * v.1 + star u.2 * v.2

theorem holonomy_balanced_pair_formula (z : ℂ) :
    holonomyPacketPair holonomyBalancedPacket
      (holonomyPhaseTransport z holonomyBalancedPacket) = (z+1)/2 := by
    have hh : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
      intro h
      rw [h] at hh
      norm_num at hh
    unfold holonomyPacketPair holonomyBalancedPacket holonomyPhaseTransport
    dsimp only
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    linear_combination -(z+1)*hh

theorem holonomy_relative_contrast (z : ℂ) (hz : Complex.normSq z = 1) :
    1 - Complex.normSq (holonomyPacketPair holonomyBalancedPacket
      (holonomyPhaseTransport z holonomyBalancedPacket)) = (1-z.re)/2 := by
    rw [holonomy_balanced_pair_formula, Complex.normSq_div]
    change z.re*z.re + z.im*z.im = 1 at hz
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero, show Complex.normSq (2 : ℂ) = 4 by norm_num [Complex.normSq_apply]]
    nlinarith

theorem holonomy_relative_contrast_pos (z : ℂ) (hz : Complex.normSq z = 1) (hne : z ≠ 1) :
    0 < 1 - Complex.normSq (holonomyPacketPair holonomyBalancedPacket
      (holonomyPhaseTransport z holonomyBalancedPacket)) := by
    rw [holonomy_relative_contrast z hz]
    change z.re*z.re + z.im*z.im = 1 at hz
    have hle : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
    have hlt : z.re < 1 := by
      refine lt_of_le_of_ne hle (fun h => hne ?_)
      apply Complex.ext
      · exact h
      · change z.im = 0
        rw [h] at hz
        nlinarith
    linarith

end

end CNNAComparison
