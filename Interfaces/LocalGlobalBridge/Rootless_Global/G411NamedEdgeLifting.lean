import Rootless_Global.G409RealNullClosure
import Rootless_Global.G377CanonicalVariationSequence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaRationalEdgeCoefficients (F : List (OmegaOrientedEdge TreeN.zero))
    (f : OmegaOrientedEdge TreeN.zero → QStar) : List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun e => (e,-f e)) F

theorem omegaRationalEdgeCoefficients_edges (F : List (OmegaOrientedEdge TreeN.zero))
    (f : OmegaOrientedEdge TreeN.zero → QStar) :
    mapL Prod.fst (omegaRationalEdgeCoefficients F f) = F := by
  induction F with
  | nil => rfl
  | cons e F ih => change e :: mapL Prod.fst (omegaRationalEdgeCoefficients F f) = e :: F; rw [ih]

def omegaRationalEdgeIntegral (F : List (OmegaOrientedEdge TreeN.zero))
    (f : OmegaOrientedEdge TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum 𝟘 (omegaRationalEdgeCoefficients F f)

theorem omegaRationalEdgeIntegral_on (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (f : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    omegaEdgeDrop TreeN.zero (omegaRationalEdgeIntegral F f) e = f e := by
  have hn : NodupL (mapL Prod.fst (omegaRationalEdgeCoefficients F f)) := by
    rw [omegaRationalEdgeCoefficients_edges]; exact hF
  have h := omegaFiniteCutSum_drop_unique 𝟘 _ hn e (-f e) (inL_mapL (fun e => (e,-f e)) he)
  rw [neg_neg] at h
  exact h

theorem omegaRationalEdgeIntegral_outside (F : List (OmegaOrientedEdge TreeN.zero))
    (f : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    omegaEdgeDrop TreeN.zero (omegaRationalEdgeIntegral F f) e = 𝟘 := by
  apply omegaFiniteCutSum_noExterior
  rw [omegaRationalEdgeCoefficients_edges]
  exact he

theorem omegaRationalEdgeIntegral_bounded (F : List (OmegaOrientedEdge TreeN.zero))
    (f : OmegaOrientedEdge TreeN.zero → QStar) :
    omegaBoundedEnergy TreeN.zero (omegaRationalEdgeIntegral F f) :=
  omegaFiniteCutSum_boundedEnergy 𝟘 _

theorem omegaFiniteEdgeIntegral_error_bound (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar) (g : OmegaOrientedEdge TreeN.zero → QStar)
    (r : QStar) (h : ∀ e, InL e F → (f e + -TreeR.ofQ (g e))*(f e + -TreeR.ofQ (g e)) ≤ TreeR.ofQ r)
    (G : List (OmegaOrientedEdge TreeN.zero)) (hG : NodupL G) :
    omegaRealEnergyOn (fun x => (omegaFiniteRealEdgeIntegral a F f).potential x +
      -(omegaPinnedRationalPotential a (omegaRationalEdgeIntegral F g) (omegaRationalEdgeIntegral_bounded F g)).potential x) G ≤
      TreeR.ofQ (natCast (countL F)*r) := by
  let P := omegaPinnedRationalPotential a (omegaRationalEdgeIntegral F g) (omegaRationalEdgeIntegral_bounded F g)
  let W := fun x => (omegaFiniteRealEdgeIntegral a F f).potential x + -P.potential x
  have hd : ∀ e, omegaRealEdgeDrop W e =
      omegaRealEdgeDrop (omegaFiniteRealEdgeIntegral a F f).potential e +
        -TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaRationalEdgeIntegral F g) e) := by
    intro e
    rw [omegaRealEdgeDrop_sub]
    have hp : omegaRealEdgeDrop P.potential e =
        TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaRationalEdgeIntegral F g) e) := by
      change omegaRealEdgeDrop (fun x => TreeR.ofQ (omegaRationalEdgeIntegral F g x) +
        -TreeR.ofQ (omegaRationalEdgeIntegral F g a)) e = _
      rw [omegaRealEdgeDrop_shift,omegaRealEdgeDrop_ofQ]
    rw [hp]
  have hs : ∀ e, ¬ InL e F → omegaRealEdgeDrop W e = 𝟘 := by
    intro e he
    rw [hd,omegaFiniteRealEdgeIntegral_outside a F f e he,omegaRationalEdgeIntegral_outside F g e he,
      TreeR.ofQ_zero,neg_zero,add_zero]
  have hb := omegaRealEnergyOn_le_support W F G hF hG hs
  have hc : omegaRealEnergyOn W F ≤ TreeR.ofQ (natCast (countL F)*r) := by
    have ht := SComplex.sumRL_le (f := omegaRealEdgeCost W) (g := fun _ => TreeR.ofQ r) F (by
      intro e he
      unfold omegaRealEdgeCost
      rw [hd,omegaFiniteRealEdgeIntegral_on a F hF f e he,omegaRationalEdgeIntegral_on F hF g e he]
      exact h e he)
    rw [SComplex.sumRL_ofQ,omegaFiniteSumConstant] at ht
    exact ht
  exact TreeR.le_trans hb hc

def omegaNamedEdgeStageValues (D : OmegaNestedRealEdgeData)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar) (n : TreeN) : OmegaOrientedEdge TreeN.zero → QStar :=
  fun e => TreeR.approxAt (names e) (TreeN.succ (omegaSelectedSoftPrecisionIndex (D.cut n) n))

def omegaNamedEdgeStageCode (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = D.value e) : OmegaNestedRationalStageCode a D where
  potential := fun n => omegaRationalEdgeIntegral (D.cut n) (omegaNamedEdgeStageValues D names n)
  bounded := fun n => omegaRationalEdgeIntegral_bounded _ _
  approx := by
    intro n G hG
    let i := omegaSelectedSoftPrecisionIndex (D.cut n) n
    have he : ∀ e, InL e (D.cut n) →
        (D.value e + -TreeR.ofQ (omegaNamedEdgeStageValues D names n e))*
          (D.value e + -TreeR.ofQ (omegaNamedEdgeStageValues D names n e)) ≤ TreeR.ofQ (eps (K := QStar) (i+i)) := by
      intro e _
      apply omegaRealClose_residual_square
      rw [← hnames e]
      exact TreeR.approxAt_close (names e) (TreeN.succ i)
    have hb := omegaFiniteEdgeIntegral_error_bound a (D.cut n) (D.nodup n) D.value _ (eps (i+i)) he G hG
    have hi := omegaSelectedSoftPrecisionIndex_bound (D.cut n) n
    have hd : eps (K := QStar) i ≤ eps i + eps i := le_add_of_nonneg_right (eps_nonneg i)
    have hm := mul_le_mul (eps_nonneg (K := QStar) i) hd (eps_nonneg i) hd
    have hc := mul_le_mul_of_nonneg_left (natCast_nonneg (countL (D.cut n))) hm
    rw [← eps_add i i] at hc
    exact TreeR.le_trans hb (TreeR.ofQ_le_ofQ (le_trans hc (le_trans hi (eps_succ_le n))))

theorem omegaNamedNestedData_tracked_lift (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = D.value e) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x = omegaNestedRealIntegratedLimit a D C :=
  omegaNestedRationalStageCode_tracked_lift a D C (omegaNamedEdgeStageCode a D names hnames)

end Rootless
end LocalStar
