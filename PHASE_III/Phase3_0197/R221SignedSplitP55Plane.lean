import Rootless_Global.G198RepresentedDualAlgebra
import Rootless_Global.G708HaarAlgebraComplexClassification
import ConsolidatedR96.P55Closed

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r221_signed_negPair_involutive {V D : Type}
    (R : SignedResponseIso V D) (p : V × D) :
    R.negPair (R.negPair p) = p := by
  cases p with
  | mk v a =>
    apply Prod.ext
    · exact R.negV_involutive v
    · exact R.negD_involutive a

theorem r221_signed_split_minus_graph {V D : Type}
    (R : SignedResponseIso V D) (v : V) (a : D) :
    R.split (v, a) = R.negPair (v, a) ↔ a = R.negD (R.toDual v) := by
  constructor
  · intro h
    have hs : R.toDual v = R.negD a := congrArg Prod.snd h
    exact (R.negD_involutive a).symm.trans (congrArg R.negD hs.symm)
  · intro ha
    have hf : R.fromDual (R.negD (R.toDual v)) = R.negV v := by
      rw [← R.to_neg, R.from_to]
    apply Prod.ext
    · change R.fromDual a = R.negV v
      rw [ha, hf]
    · change R.toDual v = R.negD a
      rw [ha, R.negD_involutive]

theorem r221_signed_split_conjugates_complex {V D : Type}
    (R : SignedResponseIso V D) (p : V × D) :
    R.split (R.complex (R.split p)) = R.negPair (R.complex p) := by
  have h := R.complex_split_anticommute (R.split p)
  rw [R.split_square] at h
  have hn := congrArg R.negPair h
  rw [r221_signed_negPair_involutive] at hn
  exact hn.symm

theorem r221_signed_complex_plus_to_minus {V D : Type}
    (R : SignedResponseIso V D) (p : V × D)
    (hs : R.split p = p) :
    R.split (R.complex p) = R.negPair (R.complex p) := by
  have h := r221_signed_split_conjugates_complex R p
  rw [hs] at h
  exact h

theorem r221_P55_complex_square (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let J := omegaHaarSpectralComplex o a d r162SevenNormalizer
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) x y
    J (J V) = omegaHaarCompletion_neg o V :=
  r163BinaryComplex_square o (r96E_P55 o).1 x y

theorem r221_P55_split_square (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let F := omegaHaarSpectralSecondReflection o a d r162SevenNormalizer
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) x y
    F (F V) = V :=
  r163BinarySplit_square o (r96E_P55 o).1 x y

theorem r221_P55_coordinates_injective
    (o : OmegaNode TreeN.zero) (x y x' y' : TreeR QStar)
    (he : omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) x y =
      omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) x' y') :
    x = x' ∧ y = y' :=
  r163BinaryCoordinates_injective o (r96E_P55 o).1 x y x' y' he

theorem r221_P55_J_not_sector_commutant (o : OmegaNode TreeN.zero) :
    ¬ R181SectorCommutant o
      (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
        (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer) := by
  exact r185SectorComplex_not_commutant o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
    omegaHaarBinarySpectralLambda (omegaHaarBinarySpectralVector o)
    (r96E_P55 o).1 r163BinaryNormalizer_normalizes (r96E_P55 o).2

theorem r221_P55_J_generator_energy (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_energy o
      (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
        (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
        (omegaHaarBinarySpectralVector o)) =
    omegaHaarCompletion_energy o (omegaHaarBinarySpectralVector o) :=
  omegaHaarSpectralComplex_mode_energy o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
    omegaHaarBinarySpectralLambda (omegaHaarBinarySpectralVector o)
    (r96E_P55 o).1 r163BinaryNormalizer_normalizes

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r221_signed_negPair_involutive
#print axioms LocalStar.Rootless.r221_signed_split_minus_graph
#print axioms LocalStar.Rootless.r221_signed_split_conjugates_complex
#print axioms LocalStar.Rootless.r221_signed_complex_plus_to_minus
#print axioms LocalStar.Rootless.r221_P55_complex_square
#print axioms LocalStar.Rootless.r221_P55_split_square
#print axioms LocalStar.Rootless.r221_P55_coordinates_injective
#print axioms LocalStar.Rootless.r221_P55_J_not_sector_commutant
#print axioms LocalStar.Rootless.r221_P55_J_generator_energy
