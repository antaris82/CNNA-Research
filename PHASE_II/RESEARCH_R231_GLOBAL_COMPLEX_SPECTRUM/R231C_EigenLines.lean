import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport
import RESEARCH_R230_P55_COMMUTATOR.R230C_KernelReduction
import RESEARCH_R225_P55_SPECTRAL_IDEMPOTENTS.R225_P55SpectralCoordinates
import RESEARCH_R226_P55_SPECTRAL_PROJECTORS.R226_P55SpectralProjectorLaws
import RESEARCH_R231_GLOBAL_COMPLEX_SPECTRUM.R231_GlobalComplexSpectrum

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r231C_plus_fixed_coords (c : R225P55Coords) (h : r225Jcoords c = r225Icoords c) :
    r225PplusCoords c = c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  have hs : s = y := congrArg (fun z : R225P55Coords => z.2.2) h
  have ht : t = -x := by
    have he := congrArg (fun z : R225P55Coords => -z.2.1) h
    change -(-t) = -x at he
    rw [neg_neg] at he
    exact he
  subst hs
  subst ht
  have hd : ∀ z : TreeR QStar, r225Half*(z+z) = z := fun z => r166Half_double z
  unfold r225PplusCoords
  simp only [neg_neg, hd]

theorem r231C_minus_fixed_coords (c : R225P55Coords) (h : r225Jcoords c = r225MinusIcoords c) :
    r225PminusCoords c = c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  have hx : x = t := congrArg (fun z : R225P55Coords => z.1.2) h
  have hs : s = -y := congrArg (fun z : R225P55Coords => z.2.2) h
  subst hx
  subst hs
  have hd : ∀ z : TreeR QStar, r225Half*(z+z) = z := fun z => r166Half_double z
  unfold r225PminusCoords
  simp only [neg_neg, hd]

theorem r231C_eigen_plus_iff (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o X = Run2B05.externalScalar o (𝟘,𝟙) X ↔ r231Ep o X = X := by
  constructor
  · intro hJ
    have h1 : r230J o X.1 = r169Frame o X.1 X.2 𝟘 (-𝟙) := congrArg Prod.fst hJ
    have h2 : r230J o X.2 = r169Frame o X.1 X.2 𝟙 𝟘 := congrArg Prod.snd hJ
    rw [r169Frame_first] at h2
    have hneg : r169Frame o X.1 X.2 𝟘 (-𝟙) = omegaHaarCompletion_scale o (-𝟙) X.2 := by
      unfold r169Frame
      rw [omegaHaarCompletion_scale_zero, omegaHaarCompletion_zero_add]
    rw [hneg] at h1
    have hX2 : r230J o (omegaHaarCompletion_scale o (-𝟙) X.1) = X.2 := by
      rw [r230_J_scale, h1, omegaHaarCompletion_scale_mul, neg_mul_neg, one_mul, omegaHaarCompletion_scale_one]
    have hS1 : r230Support o X.1 = X.1 := by
      rw [← h2]
      exact r230C_support_J o X.2
    have hS2 : r230Support o X.2 = X.2 := by
      rw [← hX2]
      exact r230C_support_J o _
    have hS : r231S o X = X := Prod.ext hS1 hS2
    have hc : r225P55Lift o (r231Coords o X) = X := (r231_support_lift o X).symm.trans hS
    have hcoord : r225Jcoords (r231Coords o X) = r225Icoords (r231Coords o X) := by
      apply r225_P55_lift_injective o
      rw [← r225_P55_Jdiag_coordinates, ← r226_P55_i, hc]
      exact hJ
    unfold r231Ep
    rw [r231C_plus_fixed_coords _ hcoord]
    exact hc
  · intro h
    have e := r231_J_plus_part o X
    rw [h] at e
    exact e

theorem r231C_eigen_minus_iff (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o X = Run2B05.externalScalar o (𝟘,-𝟙) X ↔ r231Em o X = X := by
  constructor
  · intro hJ
    have h1 : r230J o X.1 = r169Frame o X.1 X.2 𝟘 (-(-𝟙)) := congrArg Prod.fst hJ
    have h2 : r230J o X.2 = r169Frame o X.1 X.2 (-𝟙) 𝟘 := congrArg Prod.snd hJ
    rw [neg_neg, r169Frame_second] at h1
    have hneg : r169Frame o X.1 X.2 (-𝟙) 𝟘 = omegaHaarCompletion_scale o (-𝟙) X.1 := by
      unfold r169Frame
      rw [omegaHaarCompletion_scale_zero, omegaHaarCompletion_add_zero]
    rw [hneg] at h2
    have hX1 : r230J o (omegaHaarCompletion_scale o (-𝟙) X.2) = X.1 := by
      rw [r230_J_scale, h2, omegaHaarCompletion_scale_mul, neg_mul_neg, one_mul, omegaHaarCompletion_scale_one]
    have hS1 : r230Support o X.1 = X.1 := by
      rw [← hX1]
      exact r230C_support_J o _
    have hS2 : r230Support o X.2 = X.2 := by
      rw [← h1]
      exact r230C_support_J o X.1
    have hS : r231S o X = X := Prod.ext hS1 hS2
    have hc : r225P55Lift o (r231Coords o X) = X := (r231_support_lift o X).symm.trans hS
    have hcoord : r225Jcoords (r231Coords o X) = r225MinusIcoords (r231Coords o X) := by
      apply r225_P55_lift_injective o
      rw [← r225_P55_Jdiag_coordinates, ← r226_P55_minus_i, hc]
      exact hJ
    unfold r231Em
    rw [r231C_minus_fixed_coords _ hcoord]
    exact hc
  · intro h
    have e := r231_J_minus_part o X
    rw [h] at e
    exact e

theorem r231C_eigen_plus_line (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o X = Run2B05.externalScalar o (𝟘,𝟙) X ↔
      ∃ q : r173RotationCoord, X = Run2B05.externalScalar o q (r225P55Lift o r225EplusCoords) :=
  (r231C_eigen_plus_iff o X).trans (r231_Ep_fixed_iff_line o X)

theorem r231C_eigen_minus_line (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) :
    r225P55Jdiag o X = Run2B05.externalScalar o (𝟘,-𝟙) X ↔
      ∃ q : r173RotationCoord, X = Run2B05.externalScalar o q (r225P55Lift o r225EminusCoords) :=
  (r231C_eigen_minus_iff o X).trans (r231_Em_fixed_iff_line o X)

end LocalStar.Rootless
