import Rootless_Global.G411NamedEdgeLifting
import Rootless_Global.G417ExplicitNestedEdgeLift

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaNamedNestedRationalEdgeCode (D : OmegaNestedRealEdgeData)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = D.value e) : OmegaNestedRationalEdgeCode D where
  coeff := omegaNamedEdgeStageValues D names
  error := by
    intro n
    let i := omegaSelectedSoftPrecisionIndex (D.cut n) n
    have he : ∀ e, InL e (D.cut n) →
        (D.value e + -TreeR.ofQ (omegaNamedEdgeStageValues D names n e)) *
          (D.value e + -TreeR.ofQ (omegaNamedEdgeStageValues D names n e)) ≤ TreeR.ofQ (eps (K := QStar) (i+i)) := by
      intro e _
      apply omegaRealClose_residual_square
      rw [← hnames e]
      exact TreeR.approxAt_close (names e) (TreeN.succ i)
    have ht := SComplex.sumRL_le
      (f := fun e => (D.value e + -TreeR.ofQ (omegaNamedEdgeStageValues D names n e)) *
        (D.value e + -TreeR.ofQ (omegaNamedEdgeStageValues D names n e)))
      (g := fun _ => TreeR.ofQ (eps (K := QStar) (i+i))) (D.cut n) he
    rw [SComplex.sumRL_ofQ, omegaFiniteSumConstant] at ht
    have hi := omegaSelectedSoftPrecisionIndex_bound (D.cut n) n
    have hd : eps (K := QStar) i ≤ eps i + eps i := le_add_of_nonneg_right (eps_nonneg i)
    have hm := mul_le_mul (eps_nonneg (K := QStar) i) hd (eps_nonneg i) hd
    have hc := mul_le_mul_of_nonneg_left (natCast_nonneg (countL (D.cut n))) hm
    rw [← eps_add i i] at hc
    exact TreeR.le_trans ht (TreeR.ofQ_le_ofQ (le_trans hc (le_trans hi (eps_succ_le n))))

end Rootless
end LocalStar
