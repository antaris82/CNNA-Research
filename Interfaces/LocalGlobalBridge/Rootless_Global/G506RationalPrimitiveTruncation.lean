import Rootless_Global.G505FiniteGradientCylinder
import Rootless_Global.G411NamedEdgeLifting
import Rootless_Global.G488RealEnergyNearProbe

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaRationalPrimitiveTruncation (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (a : QStar)
    (c : OmegaOrientedEdge TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  fun v => omegaFiniteEdgeIntegral root F c v + a

theorem omegaRationalPrimitiveTruncation_anchor (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (a : QStar)
    (c : OmegaOrientedEdge TreeN.zero → QStar) : omegaRationalPrimitiveTruncation root F a c root = a := by
  unfold omegaRationalPrimitiveTruncation
  rw [omegaFiniteEdgeIntegral_anchor,zero_add]

theorem omegaRationalPrimitiveTruncation_drop (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (a : QStar) (c : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaRationalPrimitiveTruncation root F a c) e =
      omegaEdgeDrop TreeN.zero (omegaFiniteEdgeIntegral root F c) e := by
  change (omegaFiniteEdgeIntegral root F c e.1 + a) + -(omegaFiniteEdgeIntegral root F c (omegaStep TreeN.zero e.1 e.2) + a) = _
  exact CRing.add_sub_add_right _ _ _

theorem omegaRationalPrimitiveTruncation_outside (root : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (a : QStar) (c : OmegaOrientedEdge TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    omegaEdgeDrop TreeN.zero (omegaRationalPrimitiveTruncation root F a c) e = 𝟘 := by
  rw [omegaRationalPrimitiveTruncation_drop,omegaFiniteEdgeIntegral_drop_outside root F c e he]

theorem omegaRationalPrimitiveTruncation_energy_error (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (a : QStar) (c : OmegaOrientedEdge TreeN.zero → QStar) (t r : QStar) (ht : 𝟘 ≤ t)
    (hc : ∀ e, InL e A → (omegaRealEdgeDrop U e + -TreeR.ofQ (c e)) *
      (omegaRealEdgeDrop U e + -TreeR.ofQ (c e)) ≤ TreeR.ofQ t)
    (hr : OmegaRealPrimitiveExteriorBound U A r)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => TreeR.ofQ (omegaRationalPrimitiveTruncation root A a c v) + -U v) F ≤
      TreeR.ofQ (natCast (countL A)*t + r) := by
  let W := fun v => U v + -TreeR.ofQ (omegaRationalPrimitiveTruncation root A a c v)
  have hrev : (fun v => TreeR.ofQ (omegaRationalPrimitiveTruncation root A a c v) + -U v) = fun v => -W v := by
    funext v
    exact (CRing.neg_sub' (TreeR.ofQ (omegaRationalPrimitiveTruncation root A a c v)) (U v)).symm
  rw [hrev,omegaRealEnergyOn_neg]
  have h : omegaRealEnergyOn W F ≤ SComplex.sumRL F
      (fun e => TreeR.ofQ (ind (memB e A)*t) + omegaRealPrimitiveExteriorCost U A e) := by
    apply SComplex.sumRL_le
    intro e _
    unfold omegaRealEdgeCost
    dsimp only [W]
    rw [omegaRealEdgeDrop_sub,omegaRealEdgeDrop_ofQ,omegaRationalPrimitiveTruncation_drop]
    unfold omegaRealPrimitiveExteriorCost
    cases he : memB e A with
    | true =>
      rw [ind_true,one_mul,omegaFiniteEdgeIntegral_drop_inside root A hA c e ((memB_iff e A).mp he)]
      change _ ≤ TreeR.ofQ t + 𝟘
      rw [add_zero]
      exact hc e ((memB_iff e A).mp he)
    | false =>
      rw [ind_false,zero_mul,TreeR.ofQ_zero,omegaFiniteEdgeIntegral_drop_outside root A c e ((memB_false_iff e A).mp he),TreeR.ofQ_zero,neg_zero,add_zero]
      change omegaRealEdgeCost U e ≤ 𝟘 + omegaRealEdgeCost U e
      rw [zero_add]
      exact TreeR.le_refl _
  rw [SComplex.sumRL_add,SComplex.sumRL_ofQ] at h
  rw [TreeR.ofQ_add]
  exact TreeR.le_trans h (TreeR.add_le_add (TreeR.ofQ_le_ofQ (omegaSoftThreshold_probe_count A F hA hF t ht)) (hr F hF))

theorem omegaFiniteRealEdges_rationalApprox (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → TreeR QStar) (k : TreeN) :
    ∃ c : OmegaOrientedEdge TreeN.zero → QStar, ∀ e, InL e F →
      TreeR.RClose (omegaRealEdgeDrop U e) (TreeR.ofQ (c e)) (eps k) := by
  induction F with
  | nil => exact ⟨fun _ => 𝟘,fun _ h => False.elim h⟩
  | cons d F ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨a,ha⟩ := TreeR.exists_rat_close (omegaRealEdgeDrop U d) k
    refine ⟨fun e => if e = d then a else c e,?_⟩
    intro e he
    by_cases h : e = d
    · dsimp only
      rw [ite_eq_left h,h]
      exact ha
    · dsimp only
      rw [ite_eq_right h]
      exact hc e (he.resolve_left h)

theorem omegaRationalPrimitiveTruncation_precision (A : List (OmegaOrientedEdge TreeN.zero)) (n : TreeN) :
    natCast (countL A)*eps (K := QStar) (omegaSelectedSoftPrecisionIndex A n+omegaSelectedSoftPrecisionIndex A n) ≤ eps (TreeN.succ n) := by
  let i := omegaSelectedSoftPrecisionIndex A n
  have hd : eps (K := QStar) i ≤ eps i + eps i := le_add_of_nonneg_right (eps_nonneg i)
  have hc := mul_le_mul_of_nonneg_left (natCast_nonneg (K := QStar) (countL A))
    (mul_le_mul (eps_nonneg (K := QStar) i) hd (eps_nonneg i) hd)
  rw [← eps_add i i] at hc
  exact le_trans hc (omegaSelectedSoftPrecisionIndex_bound A n)

theorem omegaRationalPrimitiveTruncation_stage_error (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero)) (hA : NodupL A)
    (a : QStar) (c : OmegaOrientedEdge TreeN.zero → QStar) (n : TreeN)
    (hc : ∀ e, InL e A → TreeR.RClose (omegaRealEdgeDrop U e) (TreeR.ofQ (c e))
      (eps (TreeN.succ (omegaSelectedSoftPrecisionIndex A (n+n)))))
    (hr : OmegaRealPrimitiveExteriorBound U A (eps (TreeN.succ (n+n)))) :
    ∀ F, NodupL F → omegaRealEnergyOn (fun v => TreeR.ofQ (omegaRationalPrimitiveTruncation root A a c v) + -U v) F ≤ TreeR.ofQ (epsq n) := by
  intro F hF
  let i := omegaSelectedSoftPrecisionIndex A (n+n)
  have h := omegaRationalPrimitiveTruncation_energy_error root U A hA a c (eps (i+i)) (eps (TreeN.succ (n+n)))
    (eps_nonneg _) (fun e he => omegaRealClose_residual_square _ _ i (hc e he)) hr F hF
  have hb := add_le_add_right (eps (K := QStar) (TreeN.succ (n+n))) (omegaRationalPrimitiveTruncation_precision A (n+n))
  rw [eps_succ_add,eps_add n n] at hb
  exact TreeR.le_trans h (TreeR.ofQ_le_ofQ hb)

theorem omegaRationalPrimitiveTruncation_anchor_error (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (A : List (OmegaOrientedEdge TreeN.zero))
    (a : QStar) (c : OmegaOrientedEdge TreeN.zero → QStar) (n : TreeN)
    (ha : TreeR.RClose (U root) (TreeR.ofQ a) (eps (TreeN.succ n))) :
    (TreeR.ofQ (omegaRationalPrimitiveTruncation root A a c root) + -U root) *
      (TreeR.ofQ (omegaRationalPrimitiveTruncation root A a c root) + -U root) ≤ TreeR.ofQ (epsq n) := by
  rw [omegaRationalPrimitiveTruncation_anchor]
  have h := omegaRealClose_residual_square _ _ n ha
  rw [eps_add n n] at h
  rw [← CRing.neg_sub' (TreeR.ofQ a) (U root),neg_mul_neg]
  exact h

end Rootless
end LocalStar
