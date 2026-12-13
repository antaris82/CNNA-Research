import DimensionFoundation.ProjectionLaws
import LocalStar.HistoryDuality

open CSR CRing TField TOField

namespace ChildModule

variable {K : Type} [TField K] {b : TreeN}

theorem inS_negV {x : F K b} (hx : InS x) : InS (negV x) := by
  change coordSum (negV x) = 𝟘
  rw [coordSum_negV, hx, neg_zero]

theorem negV_invol (x : F K b) : negV (negV x) = x := by
  funext i
  exact neg_neg _

def signedSplit (x : F K b) : F K b :=
  addV (projL x) (negV (projS x))

theorem signedSplit_on_long (hb : TreeN.PathLT TreeN.zero b)
    {x : F K b} (hx : InL x) : signedSplit x = x := by
  unfold signedSplit
  rw [projL_of_inL hb hx, projS_of_inL hb hx]
  have hzero : negV (zeroV : F K b) = zeroV := by
    funext i
    exact neg_zero
  rw [hzero]
  exact addV_zeroV _

theorem signedSplit_on_trans (hb : TreeN.PathLT TreeN.zero b)
    {x : F K b} (hx : InS x) : signedSplit x = negV x := by
  unfold signedSplit
  rw [projL_of_inS hb hx, projS_of_inS hb hx]
  exact zero_addV _

theorem projL_signedSplit (hb : TreeN.PathLT TreeN.zero b)
    (x : F K b) : projL (signedSplit x) = projL x := by
  unfold signedSplit
  rw [projL_addV, projL_of_inL hb (projL_inL x),
    projL_of_inS hb (inS_negV (projS_inS hb x))]
  exact addV_zeroV _

theorem projS_signedSplit (hb : TreeN.PathLT TreeN.zero b)
    (x : F K b) : projS (signedSplit x) = negV (projS x) := by
  unfold signedSplit
  rw [projS_addV, projS_of_inL hb (projL_inL x),
    projS_of_inS hb (inS_negV (projS_inS hb x))]
  exact zero_addV _

theorem signedSplit_sq (hb : TreeN.PathLT TreeN.zero b)
    (x : F K b) : signedSplit (signedSplit x) = x := by
  change addV (projL (signedSplit x))
    (negV (projS (signedSplit x))) = x
  rw [projL_signedSplit hb, projS_signedSplit hb, negV_invol]
  exact projL_addV_projS x

end ChildModule

