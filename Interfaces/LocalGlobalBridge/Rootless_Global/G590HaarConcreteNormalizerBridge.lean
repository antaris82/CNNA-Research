import Rootless_Global.G575HaarBinarySpectralTarget
import Rootless_Global.G572HaarSpectralCliffordPlane
import Rootless_Global.G587ConstructiveSqrtSeven

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r163EightQ_cast : r162EightQ = natCast (K := QStar)
    (twoPow (TreeN.succ (TreeN.succ TreeN.one))) := by
  unfold r162EightQ
  rw [r162SevenQ_eq_natCast, add_comm] <;> rfl

theorem r163BinaryLambda_rational : omegaHaarBinarySpectralLambda = TreeR.ofQ (inv r162EightQ) := by
  unfold omegaHaarBinarySpectralLambda eps
  rw [r163EightQ_cast]

theorem r163BinaryAngleDefect_scalar :
    (𝟙 + -omegaHaarBinarySpectralLambda)*omegaHaarBinarySpectralLambda =
      TreeR.ofQ (r162SevenQ*inv (r162EightQ*r162EightQ)) := by
  rw [r163BinaryLambda_rational, ← TreeR.ofQ_one, ← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  have hn := LocalStar.ne_zero_of_pos r162EightQ_pos
  have hdiff : (r162EightQ + -𝟙)*inv r162EightQ = 𝟙 + -inv r162EightQ := by
    rw [right_distrib,mul_inv_self hn,neg_mul,one_mul]
  have hs : r162EightQ + -𝟙 = r162SevenQ := by
    unfold r162EightQ
    rw [add_assoc,add_neg_cancel,add_zero]
  rw [← hdiff,hs,mul_assoc,← inv_mul_distrib hn hn]

theorem r163BinaryNormalizer_normalizes :
    (r162SevenNormalizer*r162SevenNormalizer)*
      ((𝟙 + -omegaHaarBinarySpectralLambda)*omegaHaarBinarySpectralLambda) = 𝟙 := by
  rw [r163BinaryAngleDefect_scalar]
  exact r162SevenNormalizer_normalizes

theorem r163BinaryComplex_square (o : OmegaNode TreeN.zero)
    (h : OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda (omegaHaarBinarySpectralVector o))
    (x y : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let J := omegaHaarSpectralComplex o a d r162SevenNormalizer
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer (omegaHaarBinarySpectralVector o) x y
    J (J V) = omegaHaarCompletion_neg o V :=
  omegaHaarSpectralPlane_complex_square o _ _ r162SevenNormalizer omegaHaarBinarySpectralLambda _ h
    r163BinaryNormalizer_normalizes x y

theorem r163BinarySplit_square (o : OmegaNode TreeN.zero)
    (h : OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda (omegaHaarBinarySpectralVector o))
    (x y : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let F := omegaHaarSpectralSecondReflection o a d r162SevenNormalizer
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer (omegaHaarBinarySpectralVector o) x y
    F (F V) = V :=
  omegaHaarSpectralPlane_second_involution o _ _ r162SevenNormalizer omegaHaarBinarySpectralLambda _ h
    r163BinaryNormalizer_normalizes x y

theorem r163BinaryCoordinates_injective (o : OmegaNode TreeN.zero)
    (h : OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda (omegaHaarBinarySpectralVector o))
    (x y x' y' : TreeR QStar)
    (he : omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      r162SevenNormalizer (omegaHaarBinarySpectralVector o) x y =
      omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
        r162SevenNormalizer (omegaHaarBinarySpectralVector o) x' y') : x = x' ∧ y = y' :=
  omegaHaarSpectralPlane_coordinates_injective o _ _ r162SevenNormalizer omegaHaarBinarySpectralLambda _ h
    r163BinaryNormalizer_normalizes (omegaHaarBinarySpectralVector_nonzero o) x y x' y' he

end Rootless
end LocalStar
