import ConsolidatedR89.MetricConvergenceJBridge
import Rootless_Global.G572HaarSpectralCliffordPlane
import Rootless_Global.G621HaarFlatFrameConnection
import Rootless_Global.G637HaarRotationCoordinates
import Rootless_Global.G639HaarAmbientRotation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar
namespace Rootless
open Energy

/-! R90 research: source-level bridges to existing G572, G621 and G637.
All theorems below are UNCOMPILED CANDIDATES until a host kernel check.
No new plane carrier is introduced; G572 already contains it. -/

/-- R89's W on the generator is definitionally the spectral plane from G572. -/
theorem r90C_W_eq_G572 (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (s t : TreeR QStar) :
    r89C_W p a d r s t U = omegaHaarSpectralPlane p a d r U s t := by
  rfl

/-- On a G571 mode, J preserves the G572 plane and rotates its coefficients. -/
theorem r90C_W_J_closed (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (s t : TreeR QStar) :
    omegaHaarSpectralComplex p a d r (r89C_W p a d r s t U) =
      r89C_W p a d r (-t) s U := by
  change omegaHaarSpectralComplex p a d r (omegaHaarSpectralPlane p a d r U s t) =
    omegaHaarSpectralPlane p a d r U (-t) s
  exact omegaHaarSpectralPlane_complex p a d r l U h hr s t

/-- J²=-I on the entire particular G572 plane, not on all G546 vectors. -/
theorem r90C_W_J_square_on_span (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (s t : TreeR QStar) :
    omegaHaarSpectralComplex p a d r
       (omegaHaarSpectralComplex p a d r (r89C_W p a d r s t U)) =
      omegaHaarCompletion_neg p (r89C_W p a d r s t U) := by
  change omegaHaarSpectralComplex p a d r
       (omegaHaarSpectralComplex p a d r (omegaHaarSpectralPlane p a d r U s t)) =
      omegaHaarCompletion_neg p (omegaHaarSpectralPlane p a d r U s t)
  exact omegaHaarSpectralPlane_complex_square p a d r l U h hr s t

/-- Existing G572 coefficient injectivity: nonzero U suffices; no unit normalization. -/
theorem r90C_W_coeff_unique (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙)
    (hne : U ≠ omegaHaarCompletion_zero p) (s t x y : TreeR QStar)
    (he : r89C_W p a d r s t U = r89C_W p a d r x y U) :
    s=x ∧ t=y := by
  change omegaHaarSpectralPlane p a d r U s t =
    omegaHaarSpectralPlane p a d r U x y at he
  exact omegaHaarSpectralPlane_coordinates_injective p a d r l U h hr hne s t x y he

/-- A mode normalized to energy 1 is an orthonormal frame for G637. -/
theorem r90C_mode_unitFrame (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙)
    (hunit : omegaHaarCompletion_energy p U = 𝟙) :
    r170OrthonormalFrame p U (omegaHaarSpectralComplex p a d r U) := by
  unfold r170OrthonormalFrame
  constructor
  · rw [omegaHaarCompletion_pair_self]
    exact hunit
  constructor
  · rw [omegaHaarCompletion_pair_self,
      omegaHaarSpectralComplex_mode_energy p a d r l U h hr]
    exact hunit
  · exact omegaHaarSpectralComplex_diagonal_zero p a d r U

/-- G637 multiplication on a G571-normalized mode's G572 coordinates. -/
theorem r90C_mode_rotation_comp (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U)
    (hr : (r*r)*((𝟙 + -l)*l) = 𝟙)
    (hunit : omegaHaarCompletion_energy p U = 𝟙) (q s : r173RotationCoord)
    (x y : TreeR QStar) :
    r173RotationAction p U (omegaHaarSpectralComplex p a d r U) q
      (r173RotationAction p U (omegaHaarSpectralComplex p a d r U) s
         (omegaHaarSpectralPlane p a d r U x y)) =
    r173RotationAction p U (omegaHaarSpectralComplex p a d r U)
      (r173RotationMul q s) (omegaHaarSpectralPlane p a d r U x y) := by
  exact r173RotationAction_comp p U (omegaHaarSpectralComplex p a d r U) q s
    (r90C_mode_unitFrame p a d r l U h hr hunit) x y

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r90C_W_eq_G572
#print axioms LocalStar.Rootless.r90C_W_J_closed
#print axioms LocalStar.Rootless.r90C_W_J_square_on_span
#print axioms LocalStar.Rootless.r90C_W_coeff_unique
#print axioms LocalStar.Rootless.r90C_mode_unitFrame
#print axioms LocalStar.Rootless.r90C_mode_rotation_comp
