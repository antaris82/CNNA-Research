import Rootless_Global.G318CertifiedCutFiniteDtN

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaBalancedCutDtNEnergySequence
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A : TreeN → QStar) (a : OmegaNode TreeN.zero) (k : TreeN) : TreeR QStar :=
  TreeR.ofQ (omegaCutFiniteDtNEnergy a (omegaBalancedSidePotential (TreeN.succ b) z label A)
    ((omegaBalancedSideDerivedCut b z label hl A).cuts
      ((omegaBalancedSideDerivedCut b z label hl A).modulus k)))

theorem omegaBalancedCutDtNEnergySequence_converges
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo (omegaBalancedCutDtNEnergySequence b z label hl A a)
      (omegaBalancedSideEnergySupData b z label hl A).sup :=
  omegaBalancedSectorCutFiniteDtNEnergy_converges b z label hl A a

theorem omegaBalancedPolarizedFiniteDtNEnergies_converge
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun k => (omegaBalancedCutDtNEnergySequence b z label hl (fun c => A c + B c) a k +
        -omegaBalancedCutDtNEnergySequence b z label hl A a k) +
        -omegaBalancedCutDtNEnergySequence b z label hl B a k)
      (omegaBalancedCrossEnergy b z label hl A B + omegaBalancedCrossEnergy b z label hl A B) := by
  have hp := omegaBalancedCutDtNEnergySequence_converges b z label hl (fun c => A c + B c) a
  have hA := omegaBalancedCutDtNEnergySequence_converges b z label hl A a
  have hB := omegaBalancedCutDtNEnergySequence_converges b z label hl B a
  have h := TreeR.converges_add (TreeR.converges_add hp (TreeR.converges_neg hA))
    (TreeR.converges_neg hB)
  have he : ((omegaBalancedSideEnergySupData b z label hl (fun c => A c + B c)).sup +
      -(omegaBalancedSideEnergySupData b z label hl A).sup) +
      -(omegaBalancedSideEnergySupData b z label hl B).sup =
      omegaBalancedCrossEnergy b z label hl A B + omegaBalancedCrossEnergy b z label hl A B := by
    rw [omegaBalancedGlobalEnergy_polarization]
    simp only [add_assoc, add_comm, add_left_comm, add_neg_cancel, zero_add]
  rw [he] at h
  exact h

theorem omegaBalancedCrossEnergy_polarizedFiniteDtN_limit
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : TreeN → QStar) (a : OmegaNode TreeN.zero) :
    TreeR.ConvergesTo
      (fun k => TreeR.ofQ omegaHalfQ *
        ((omegaBalancedCutDtNEnergySequence b z label hl (fun c => A c + B c) a k +
          -omegaBalancedCutDtNEnergySequence b z label hl A a k) +
          -omegaBalancedCutDtNEnergySequence b z label hl B a k))
      (omegaBalancedCrossEnergy b z label hl A B) := by
  have h := TreeR.converges_mul (omegaRealConverges_constant (TreeR.ofQ omegaHalfQ))
    (omegaBalancedPolarizedFiniteDtNEnergies_converge b z label hl A B a)
  have he : TreeR.ofQ omegaHalfQ *
      (omegaBalancedCrossEnergy b z label hl A B + omegaBalancedCrossEnergy b z label hl A B) =
      omegaBalancedCrossEnergy b z label hl A B := by
    unfold omegaBalancedCrossEnergy
    rw [← TreeR.ofQ_add, ← TreeR.ofQ_mul, omegaHalfQ_double]
  rw [he] at h
  exact h

end Rootless
end LocalStar
