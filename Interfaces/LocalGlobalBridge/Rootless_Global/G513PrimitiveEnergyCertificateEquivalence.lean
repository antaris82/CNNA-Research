import Rootless_Global.G512PrimitiveSupDataTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaPrimitiveTruncation_halfTail (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) (k : TreeN) :
    OmegaRealPrimitiveExteriorBound U (D.cuts k) (eps (TreeN.succ k)) := by
  intro F hF
  have hk : TreeN.PathLE (TreeN.succ k) (TreeN.succ (k+k)) :=
    TreeN.PathLE.succ_le _ _ (TreeN.le_add k k)
  exact TreeR.le_trans (D.tail k F hF) (TreeR.ofQ_le_ofQ (eps_le_eps hk))

def omegaPrimitiveTruncation_energySeq (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) (k : TreeN) : CSeq QStar :=
  omegaRealNamedEnergySeq (D.edgeNames k) (D.cuts k)

theorem omegaPrimitiveTruncation_energySeq_rep (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) (k : TreeN) :
    TreeR.mkR (omegaPrimitiveTruncation_energySeq root U D k) = omegaRealEnergyOn U (D.cuts k) :=
  omegaRealNamedEnergySeq_rep U (D.edgeNames k) (D.cuts k) (D.edgeValues k)

def omegaPrimitiveTruncation_energyUpper (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) (k : TreeN) : QStar :=
  (TreeR.approxAt (omegaPrimitiveTruncation_energySeq root U D k) (TreeN.succ (TreeN.succ k)) +
    eps (TreeN.succ (TreeN.succ k))) + eps (TreeN.succ k)

theorem omegaPrimitiveTruncation_energyUpper_valid (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) (k : TreeN)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn U F ≤ TreeR.ofQ (omegaPrimitiveTruncation_energyUpper root U D k) := by
  have hc := TreeR.approxAt_close (omegaPrimitiveTruncation_energySeq root U D k) (TreeN.succ (TreeN.succ k))
  rw [omegaPrimitiveTruncation_energySeq_rep root U D k] at hc
  have h := omegaRealEnergyOn_le_probe_add_exterior U (D.cuts k) F (D.nodup k) hF _
    (omegaPrimitiveTruncation_halfTail root U D k)
  have hh := TreeR.le_trans h (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k))) hc.1)
  unfold omegaPrimitiveTruncation_energyUpper
  rw [TreeR.ofQ_add,TreeR.ofQ_add]
  exact hh

theorem omegaPrimitiveTruncation_energyUpper_sharp (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) (k : TreeN) :
    TreeR.ofQ (omegaPrimitiveTruncation_energyUpper root U D k) ≤ omegaRealEnergyOn U (D.cuts k) + TreeR.ofQ (eps k) := by
  have hc := TreeR.approxAt_close (omegaPrimitiveTruncation_energySeq root U D k) (TreeN.succ (TreeN.succ k))
  rw [omegaPrimitiveTruncation_energySeq_rep root U D k] at hc
  have hh := TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ k)))
    (TreeR.add_le_add_right (TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ k)))) hc.2)
  rw [add_assoc (omegaRealEnergyOn U (D.cuts k)),omegaRealDoubleEps_succ (TreeN.succ k),
    add_assoc (omegaRealEnergyOn U (D.cuts k)),omegaRealDoubleEps_succ k] at hh
  unfold omegaPrimitiveTruncation_energyUpper
  rw [TreeR.ofQ_add,TreeR.ofQ_add]
  exact hh

def omegaPrimitiveTruncation_supData (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) :
    TreeR.SupData (OmegaRealSampleEnergySet U) where
  u := omegaPrimitiveTruncation_energyUpper root U D
  s := fun k => omegaRealEnergyOn U (D.cuts k)
  mem := fun k => ⟨D.cuts k,D.nodup k,rfl⟩
  upper := by
    intro k x hx
    obtain ⟨F,hF,rfl⟩ := hx
    exact omegaPrimitiveTruncation_energyUpper_valid root U D k F hF
  approx := omegaPrimitiveTruncation_energyUpper_sharp root U D

theorem omegaPrimitiveTruncation_energy_exists (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U) :
    ∃ E : TreeR QStar, TreeR.IsLUB (OmegaRealSampleEnergySet U) E :=
  ⟨(omegaPrimitiveTruncation_supData root U D).sup,(omegaPrimitiveTruncation_supData root U D).isLUB⟩

theorem omegaPrimitiveSupData_iff_truncationData_of_names (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (names : OmegaOrientedEdge TreeN.zero → CSeq QStar)
    (hnames : ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop U e) :
    Nonempty (TreeR.SupData (OmegaRealSampleEnergySet U)) ↔ Nonempty (OmegaPrimitiveTruncationData root U) := by
  constructor
  · intro h
    obtain ⟨D⟩ := h
    obtain ⟨a,ha⟩ := TreeR.exists_rep (U root)
    exact ⟨omegaPrimitiveTruncationData_of_supData root U names hnames a ha D⟩
  · intro h
    obtain ⟨D⟩ := h
    exact ⟨omegaPrimitiveTruncation_supData root U D⟩

end Rootless
end LocalStar
