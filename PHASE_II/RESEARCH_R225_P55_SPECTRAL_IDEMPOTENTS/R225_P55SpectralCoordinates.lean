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

namespace LocalStar.Rootless

/-- Coefficients of the external complexification of the concrete P55 real plane.
    No quotient representatives and no global J^2 = -I are assumed. -/
abbrev R225P55Coords := r173RotationCoord × r173RotationCoord

def r225P55Lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) : R180ComplexVector o :=
  (omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) c.1.1 c.1.2,
   omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer
      (omegaHaarBinarySpectralVector o) c.2.1 c.2.2)

def r225P55Jdiag (o : OmegaNode TreeN.zero) (X : R180ComplexVector o) : R180ComplexVector o :=
  (omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer X.1,
   omegaHaarSpectralComplex o (omegaHaarWitnessBinaryIndex o)
      (omegaHaarWitnessTernaryIndex o) r162SevenNormalizer X.2)

/-- Real coordinates of J_C and i_ext; only J_C needs the P55-mode property. -/
def r225Jcoords (c : R225P55Coords) : R225P55Coords :=
  ((-c.1.2, c.1.1), (-c.2.2, c.2.1))

def r225Icoords (c : R225P55Coords) : R225P55Coords :=
  ((-c.2.1, -c.2.2), (c.1.1, c.1.2))

def r225MinusIcoords (c : R225P55Coords) : R225P55Coords :=
  ((c.2.1,c.2.2), (-c.1.1,-c.1.2))

def r225NegCoords (c : R225P55Coords) : R225P55Coords :=
  ((-c.1.1,-c.1.2),(-c.2.1,-c.2.2))

/-- J_C has the quarter-turn coordinates on the concrete complexified P55 plane. -/
theorem r225_P55_Jdiag_coordinates (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r225P55Jdiag o (r225P55Lift o c) = r225P55Lift o (r225Jcoords c) := by
  apply Prod.ext
  · exact omegaHaarSpectralPlane_complex o
      (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      r162SevenNormalizer omegaHaarBinarySpectralLambda
      (omegaHaarBinarySpectralVector o)
      (r96E_P55 o).1 r163BinaryNormalizer_normalizes c.1.1 c.1.2
  · exact omegaHaarSpectralPlane_complex o
      (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      r162SevenNormalizer omegaHaarBinarySpectralLambda
      (omegaHaarBinarySpectralVector o)
      (r96E_P55 o).1 r163BinaryNormalizer_normalizes c.2.1 c.2.2

/-- Algebraic square on the actual coefficient carrier, not on global H. -/
theorem r225_P55_Jcoords_square (c : R225P55Coords) :
    r225Jcoords (r225Jcoords c) = r225NegCoords c := by
  rcases c with ⟨⟨x,y⟩,⟨s,t⟩⟩
  dsimp only [r225Jcoords,r225NegCoords]

/-- Constructive four-real-coordinate embedding is injective by the proved P55 nonzero mode. -/
theorem r225_P55_lift_injective (o : OmegaNode TreeN.zero)
    (c d : R225P55Coords) (h : r225P55Lift o c = r225P55Lift o d) : c = d := by
  have hl : c.1 = d.1 := by
    obtain ⟨hx,hy⟩ := omegaHaarSpectralPlane_coordinates_injective o
      (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      r162SevenNormalizer omegaHaarBinarySpectralLambda
      (omegaHaarBinarySpectralVector o)
      (r96E_P55 o).1 r163BinaryNormalizer_normalizes (r96E_P55 o).2
      c.1.1 c.1.2 d.1.1 d.1.2 (congrArg Prod.fst h)
    exact Prod.ext hx hy
  have hr : c.2 = d.2 := by
    obtain ⟨hx,hy⟩ := omegaHaarSpectralPlane_coordinates_injective o
      (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      r162SevenNormalizer omegaHaarBinarySpectralLambda
      (omegaHaarBinarySpectralVector o)
      (r96E_P55 o).1 r163BinaryNormalizer_normalizes (r96E_P55 o).2
      c.2.1 c.2.2 d.2.1 d.2.2 (congrArg Prod.snd h)
    exact Prod.ext hx hy
  exact Prod.ext hl hr

/-- Coordinate square relation transported to the actual external Haar pair carrier. -/
theorem r225_P55_Jdiag_square_on_lift (o : OmegaNode TreeN.zero) (c : R225P55Coords) :
    r225P55Jdiag o (r225P55Jdiag o (r225P55Lift o c)) =
      r225P55Lift o (r225NegCoords c) := by
  rw [r225_P55_Jdiag_coordinates o c,
    r225_P55_Jdiag_coordinates o (r225Jcoords c),r225_P55_Jcoords_square]

/-- Coordinate eigenvectors for the two different external complex eigenvalues. -/
def r225EplusCoords : R225P55Coords := ((𝟙,𝟘),(𝟘,-𝟙))
def r225EminusCoords : R225P55Coords := ((𝟙,𝟘),(𝟘,𝟙))

theorem r225_P55_plus_eigen_coordinates :
    r225Jcoords r225EplusCoords = r225Icoords r225EplusCoords := by
  dsimp only [r225Jcoords,r225Icoords,r225EplusCoords]
  simp only [neg_zero,neg_neg]

theorem r225_P55_minus_eigen_coordinates :
    r225Jcoords r225EminusCoords = r225MinusIcoords r225EminusCoords := by
  dsimp only [r225Jcoords,r225MinusIcoords,r225EminusCoords]
  simp only [neg_zero]

/-- Exactly the coefficients of (I - i J_C)/2 and (I + i J_C)/2.
    Laws are NOT yet asserted as kernel-proved. -/
def r225Half : TreeR QStar := TreeR.ofQ (eps (K := QStar) TreeN.one)

def r225PplusCoords (c : R225P55Coords) : R225P55Coords :=
  let h := r225Half
  ((h*(c.1.1 + -c.2.2),h*(c.1.2 + c.2.1)),
   (h*(c.2.1 + c.1.2),h*(c.2.2 + -c.1.1)))

def r225PminusCoords (c : R225P55Coords) : R225P55Coords :=
  let h := r225Half
  ((h*(c.1.1 + c.2.2),h*(c.1.2 + -c.2.1)),
   (h*(c.2.1 + -c.1.2),h*(c.2.2 + c.1.1)))

/-- Concrete realization on the known image; not a global projector on arbitrary H_ext. -/
def r225PplusOnCoords (o : OmegaNode TreeN.zero) (c : R225P55Coords) : R180ComplexVector o :=
  r225P55Lift o (r225PplusCoords c)

def r225PminusOnCoords (o : OmegaNode TreeN.zero) (c : R225P55Coords) : R180ComplexVector o :=
  r225P55Lift o (r225PminusCoords c)


end LocalStar.Rootless

