import ConsolidatedRun2.B05DoubledResponseAction

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.Run2B05

/-- Diagonal action of an arbitrary finite ordered reflection history on the
    PRE-EXISTING external complex pair carrier; no second Hermitian form. -/
def r223HistoryDiagonal (p : OmegaNode TreeN.zero)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (X : R180ComplexVector p) : R180ComplexVector p :=
  (r181ResponseEval p (r186HistoryExpr L) X.1,
   r181ResponseEval p (r186HistoryExpr L) X.2)

/-- Reuse the real G716 history-isometry; the Hermitian pairing is the
    EXISTING Run2B05.externalHermitian, not a new duplicate definition. -/
theorem r223_history_hermitian_unitary (p : OmegaNode TreeN.zero)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (X Y : R180ComplexVector p) :
    externalHermitian p (r223HistoryDiagonal p L X) (r223HistoryDiagonal p L Y) =
      externalHermitian p X Y := by
  simp only [externalHermitian_coordinates, r223HistoryDiagonal, r186History_pair]

/-- Every finite real history acts complex-linearly after existing Run2B05
    scalar multiplication, without pretending the history itself selects J. -/
theorem r223_history_complex_linear (p : OmegaNode TreeN.zero)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (q : r173RotationCoord) (X : R180ComplexVector p) :
    r223HistoryDiagonal p L (externalScalar p q X) =
      externalScalar p q (r223HistoryDiagonal p L X) := by
  apply Prod.ext
  · simp only [r223HistoryDiagonal, externalScalar, r169Frame,
      r181ResponseEval_add, r181ResponseEval_scale]
  · simp only [r223HistoryDiagonal, externalScalar, r169Frame,
      r181ResponseEval_add, r181ResponseEval_scale]

/-- The formal star of a finite history supplies its concrete inverse on the
    pre-existing doubled carrier. -/
def r223HistoryStarDiagonal (p : OmegaNode TreeN.zero)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (X : R180ComplexVector p) : R180ComplexVector p :=
  (r181ResponseEval p (r181ResponseStar (r186HistoryExpr L)) X.1,
   r181ResponseEval p (r181ResponseStar (r186HistoryExpr L)) X.2)

theorem r223_history_star_left (p : OmegaNode TreeN.zero)
    (L : List (OmegaHaarAnchorIndex × OmegaHaarAnchorIndex))
    (X : R180ComplexVector p) :
    r223HistoryStarDiagonal p L (r223HistoryDiagonal p L X) = X := by
  apply Prod.ext
  · simp only [r223HistoryStarDiagonal, r223HistoryDiagonal, r186History_star_left]
  · simp only [r223HistoryStarDiagonal, r223HistoryDiagonal, r186History_star_left]

end LocalStar.Rootless.Run2B05

