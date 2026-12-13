import LocalStar.FiveNonSquare
import TreeAnalysis.FoundationsClosure
import Rootless_Global.G565HaarResponseIteration
import Rootless_Global.G637HaarRotationCoordinates
import ConsolidatedR96.P55Closed
import Rootless_Global.G568HaarResponseCovariance
import Rootless_Ends.H1cForwardSeparation
import Rootless_Global.G0tPrimitiveEdgeCut
import Rootless_Global.G569HaarAngleCompression
import LocalStar.PolyIdentity
import Rootless_Global.G590HaarConcreteNormalizerBridge
import Rootless_Global.G420IntrinsicShiftedHaarMode
import Rootless_Global.G573HaarAngleSpectralDefect
import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import Rootless_Global.G615HaarPolarFrameTransport
import Rootless_Global.G572HaarSpectralCliffordPlane
import ConsolidatedRun2.B05DoubledResponseAction
import Rootless_Global.G604MarkedShellRationalRotor
import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G735GreenMedianReconstruction
import Rootless_Global.G440SelectedConeLaminarity
import Rootless_Global.G249ResponseClockVersusHeight
import Rootless_Global.G581HaarReflectionTwistedPair
import ConsolidatedR84.SqrtTotal
import Rootless_Global.G457HaarCommonCutDtN
import LocalStar.NormalFormCompatibility

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

/-- The concrete P55 complex operator is isometric on the entire two-dimensional
    plane, not only on its generating vector. This is NOT a global J-isometry. -/
theorem r224_P55_J_pair_isometry (o : OmegaNode TreeN.zero)
    (x y s t : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let J := omegaHaarSpectralComplex o a d r162SevenNormalizer
    let U := omegaHaarBinarySpectralVector o
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer U
    omegaHaarCompletion_pair o (J (V x y)) (J (V s t)) =
      omegaHaarCompletion_pair o (V x y) (V s t) := by
  exact omegaHaarSpectralComplex_pair_isometry o
    (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
    r162SevenNormalizer
    (omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) x y)
    (omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) s t)
    (r163BinaryComplex_square o (r96E_P55 o).1 s t)

/-- Energy is preserved on each point of the concrete P55 plane. -/
theorem r224_P55_J_energy_isometry (o : OmegaNode TreeN.zero)
    (x y : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let J := omegaHaarSpectralComplex o a d r162SevenNormalizer
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) x y
    omegaHaarCompletion_energy o (J V) = omegaHaarCompletion_energy o V := by
  dsimp only
  rw [← omegaHaarCompletion_pair_self o
      (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
        (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
        (omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
          (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
          (omegaHaarBinarySpectralVector o) x y)),
    ← omegaHaarCompletion_pair_self o
      (omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
        (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
        (omegaHaarBinarySpectralVector o) x y)]
  exact r224_P55_J_pair_isometry o x y x y

/-- The Gram pairing of the P55 coordinates equals a common positive energy
    scalar times the standard Euclidean dot product, without assuming E(U)=1. -/
theorem r224_P55_plane_gram (o : OmegaNode TreeN.zero)
    (x y s t : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let U := omegaHaarBinarySpectralVector o
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer U
    omegaHaarCompletion_pair o (V x y) (V s t) =
      (omegaHaarCompletion_pair o U U) * (x*s) +
      (omegaHaarCompletion_pair o U U) * (y*t) := by
  change omegaHaarCompletion_pair o
    (r169Frame o (omegaHaarBinarySpectralVector o)
      (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
        (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
        (omegaHaarBinarySpectralVector o)) x y)
    (r169Frame o (omegaHaarBinarySpectralVector o)
      (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
        (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
        (omegaHaarBinarySpectralVector o)) s t) = _
  exact r169Frame_pair o
    (omegaHaarBinarySpectralVector o)
    (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
      (omegaHaarBinarySpectralVector o))
    (omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o)
      (omegaHaarBinarySpectralVector o))
    (omegaHaarCompletion_pair o (omegaHaarBinarySpectralVector o)
      (omegaHaarBinarySpectralVector o))
    rfl
    (omegaHaarSpectralComplex_pair_isometry o
      (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) (omegaHaarBinarySpectralVector o)
      (omegaHaarSpectralComplex_square o
        (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
        r162SevenNormalizer omegaHaarBinarySpectralLambda
        (omegaHaarBinarySpectralVector o)
        (r96E_P55 o).1 r163BinaryNormalizer_normalizes))
    (omegaHaarSpectralComplex_diagonal_zero o
      (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      r162SevenNormalizer (omegaHaarBinarySpectralVector o))
    x y s t

/-- Real complex structure rotates every coordinate vector by a quarter turn. -/
theorem r224_P55_J_coordinates (o : OmegaNode TreeN.zero)
    (x y : TreeR QStar) :
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    let U := omegaHaarBinarySpectralVector o
    let V := omegaHaarSpectralPlane o a d r162SevenNormalizer U
    omegaHaarSpectralComplex o a d r162SevenNormalizer (V x y) = V (-y) x := by
  exact omegaHaarSpectralPlane_complex o
    (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
    r162SevenNormalizer omegaHaarBinarySpectralLambda
    (omegaHaarBinarySpectralVector o)
    (r96E_P55 o).1 r163BinaryNormalizer_normalizes x y

end Rootless
end LocalStar

