import Rootless_Global.G319PolarizedFiniteDtN

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaCertifiedCutFiniteDtNEnergy_allDepth_converges
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaCutFiniteDtNEnergy a U (C.cuts n)))
      (omegaCertifiedCutEnergySupData U C).sup := by
  intro k
  refine ⟨C.modulus k, ?_⟩
  intro n hn
  let D := omegaCertifiedCutEnergySupData U C
  have hf : omegaCutFiniteDtNEnergy a U (C.cuts n) = omegaEnergyOn TreeN.zero U (C.cuts n) :=
    omegaCutFiniteDtNEnergy_exact a U _ (C.nodup n)
  have hlower : TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts n)) ≤ D.sup := by
    apply D.le_sup
    refine ⟨C.cuts n, C.nodup n, ?_⟩
    exact (omegaRealEnergyOn_ofQ U _).symm
  have heps : (𝟘 : TreeR QStar) ≤ TreeR.ofQ (eps (K := QStar) k) :=
    TreeR.ofQ_le_ofQ (eps_nonneg k)
  have hfirst : TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts n)) ≤
      D.sup + TreeR.ofQ (eps (K := QStar) k) := by
    have hh := TreeR.add_le_add_left D.sup heps
    rw [add_zero] at hh
    exact TreeR.le_trans hlower hh
  have htail := omegaPrimitiveExteriorBound_mono U (C.cuts (C.modulus k)) (C.cuts n)
    (C.nested (C.modulus k) n hn) (eps (K := QStar) k) (C.tail k)
  have hsecond : D.sup ≤ TreeR.ofQ (omegaEnergyOn TreeN.zero U (C.cuts n)) +
      TreeR.ofQ (eps (K := QStar) k) := by
    apply D.isLUB.2
    intro x hx
    obtain ⟨F, hF, rfl⟩ := hx
    rw [omegaRealEnergyOn_ofQ, ← TreeR.ofQ_add]
    exact TreeR.ofQ_le_ofQ (omegaEnergyOn_le_cut_add_tail U (C.cuts n) F
      (C.nodup n) hF _ htail)
  change TreeR.ofQ (omegaCutFiniteDtNEnergy a U (C.cuts n)) ≤
      D.sup + TreeR.ofQ (eps (K := QStar) k) ∧
    D.sup ≤ TreeR.ofQ (omegaCutFiniteDtNEnergy a U (C.cuts n)) +
      TreeR.ofQ (eps (K := QStar) k)
  rw [hf]
  exact ⟨hfirst, hsecond⟩

def omegaBalancedCommonCutDtNEnergy
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A : TreeN → QStar) (a : OmegaNode TreeN.zero) (n : TreeN) : TreeR QStar :=
  TreeR.ofQ (omegaCutFiniteDtNEnergy a (omegaBalancedSidePotential (TreeN.succ b) z label A)
    (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
      (TreeN.succ (TreeN.succ b)) n))

theorem omegaBalancedCommonCutDtNEnergy_converges
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo (omegaBalancedCommonCutDtNEnergy b z label hl A a)
      (omegaBalancedSideEnergySupData b z label hl A).sup :=
  omegaCertifiedCutFiniteDtNEnergy_allDepth_converges a _
    (omegaBalancedSideDerivedCut b z label hl A)

theorem omegaBalancedCommonCut_polarization_converges
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ omegaHalfQ *
        ((omegaBalancedCommonCutDtNEnergy b z label hl (fun c => A c + B c) a n +
          -omegaBalancedCommonCutDtNEnergy b z label hl A a n) +
          -omegaBalancedCommonCutDtNEnergy b z label hl B a n))
      (omegaBalancedCrossEnergy b z label hl A B) := by
  have hp := omegaBalancedCommonCutDtNEnergy_converges b z label hl (fun c => A c + B c) a
  have hA := omegaBalancedCommonCutDtNEnergy_converges b z label hl A a
  have hB := omegaBalancedCommonCutDtNEnergy_converges b z label hl B a
  have h := TreeR.converges_mul (omegaRealConverges_constant (TreeR.ofQ omegaHalfQ))
    (TreeR.converges_add (TreeR.converges_add hp (TreeR.converges_neg hA)) (TreeR.converges_neg hB))
  have he : TreeR.ofQ omegaHalfQ *
      (((omegaBalancedSideEnergySupData b z label hl (fun c => A c + B c)).sup +
        -(omegaBalancedSideEnergySupData b z label hl A).sup) +
        -(omegaBalancedSideEnergySupData b z label hl B).sup) =
      omegaBalancedCrossEnergy b z label hl A B := by
    rw [omegaBalancedGlobalEnergy_polarization]
    have hs : ((omegaBalancedSideEnergySupData b z label hl A).sup +
        (omegaBalancedSideEnergySupData b z label hl B).sup +
        (omegaBalancedCrossEnergy b z label hl A B + omegaBalancedCrossEnergy b z label hl A B) +
        -(omegaBalancedSideEnergySupData b z label hl A).sup) +
        -(omegaBalancedSideEnergySupData b z label hl B).sup =
        omegaBalancedCrossEnergy b z label hl A B + omegaBalancedCrossEnergy b z label hl A B := by
      simp only [add_assoc, add_comm, add_left_comm, add_neg_cancel, zero_add]
    rw [hs]
    unfold omegaBalancedCrossEnergy
    rw [← TreeR.ofQ_add, ← TreeR.ofQ_mul, omegaHalfQ_double]
  rw [he] at h
  exact h

end Rootless
end LocalStar
