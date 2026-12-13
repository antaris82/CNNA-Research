import Rootless_Global.G302BalancedShellRecursion
import Rootless_Global.G0j49FiniteEdgeEnergyConvergence
import Rootless_Global.G300CertifiedCutSupremum

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaBalancedAmplitudeNorm (b : TreeN) (amplitude : TreeN → QStar) : QStar :=
  FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx * amplitude c.idx)

theorem omegaBalancedShellEnergy_zero (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) :
    omegaBalancedShellEnergy b z label hl amplitude TreeN.zero =
      omegaBalancedAmplitudeNorm b amplitude *
        (omegaSectorLevelDrop b TreeN.zero 𝟙 * omegaSectorLevelDrop b TreeN.zero 𝟙) := by
  unfold omegaBalancedShellEnergy
  rw [omegaBalancedSide_shell_energy_exact]
  change FinSum.sumC (TreeN.succ b) (fun c =>
    (amplitude c.idx * amplitude c.idx) *
      (omegaSectorLevelDrop b TreeN.zero 𝟙 * omegaSectorLevelDrop b TreeN.zero 𝟙)) = _
  rw [LocalStar.sumC_mul_right]
  rfl

theorem omegaBalancedShellEnergy_proportional (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (n : TreeN) :
    omegaBalancedShellEnergy b z label hl amplitude n =
      (omegaBalancedAmplitudeNorm b amplitude * inv (omegaNoteArity b)) *
        omegaMatchedSideShellEnergy b z label hl 𝟙 n := by
  induction n with
  | nil =>
      change omegaBalancedShellEnergy b z label hl amplitude TreeN.zero =
        (omegaBalancedAmplitudeNorm b amplitude * inv (omegaNoteArity b)) *
          omegaMatchedSideShellEnergy b z label hl 𝟙 TreeN.zero
      rw [omegaBalancedShellEnergy_zero, omegaMatchedSideShellEnergy_exact]
      change omegaBalancedAmplitudeNorm b amplitude *
          (omegaSectorLevelDrop b TreeN.zero 𝟙 * omegaSectorLevelDrop b TreeN.zero 𝟙) =
        (omegaBalancedAmplitudeNorm b amplitude * inv (omegaNoteArity b)) *
          (𝟙 * (omegaNoteArity b * (omegaSectorLevelDrop b TreeN.zero 𝟙 * omegaSectorLevelDrop b TreeN.zero 𝟙)))
      rw [one_mul, mul_assoc, ← mul_assoc (inv (omegaNoteArity b)) (omegaNoteArity b),
        LocalStar.inv_mul_self (omegaNoteArity_ne_zero b), one_mul]
  | cons c n ih =>
      cases c
      change omegaBalancedShellEnergy b z label hl amplitude (TreeN.succ n) =
        (omegaBalancedAmplitudeNorm b amplitude * inv (omegaNoteArity b)) *
          omegaMatchedSideShellEnergy b z label hl 𝟙 (TreeN.succ n)
      rw [omegaBalancedShellEnergy_succ, omegaMatchedSideShellEnergy_succ, ih]
      rw [mul_left_comm (inv (omegaNoteArity b))]

theorem omegaBalancedCutEnergy_proportional (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (n : TreeN) :
    omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n) =
      (omegaBalancedAmplitudeNorm b amplitude * inv (omegaNoteArity b)) *
      omegaEnergyOn TreeN.zero (omegaMatchedSidePotential b z label 𝟙)
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n) := by
  rw [omegaMatchedSide_cut_energy]
  induction n with
  | nil =>
      change (𝟘 : QStar) = _ * 𝟘
      rw [mul_zero]
  | cons c n ih =>
      cases c
      change omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude)
        (appL (omegaSectorLevelEdges TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n)
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n)) =
        (omegaBalancedAmplitudeNorm b amplitude * inv (omegaNoteArity b)) *
          (omegaMatchedSideShellEnergy b z label hl 𝟙 n +
            omegaMatchedSidePartialShellEnergy b z label hl 𝟙 n)
      unfold omegaEnergyOn at ⊢
      rw [sumL_appL, ← omegaEnergyOn, ← omegaEnergyOn, ih,
        ← omegaBalancedShellEnergy, omegaBalancedShellEnergy_proportional, left_distrib]

theorem omegaBalancedSide_global_energy_formula
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) :
    (omegaBalancedSideEnergySupData b z label hl amplitude).sup =
      TreeR.ofQ ((omegaBalancedAmplitudeNorm (TreeN.succ b) amplitude *
        inv (omegaNoteArity (TreeN.succ b))) *
        omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) := by
  let j := TOField.archBound (omegaSelectedAmplitudeSquareSum (TreeN.succ b) amplitude)
  let C := omegaBalancedSideDerivedCut b z label hl amplitude
  let M := omegaMatchedSideCertifiedCut b z label hl 𝟙
  have hbal := omegaCertifiedCutEnergy_samples_converge
    (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) C
  have hmat := omegaCertifiedCutEnergy_samples_converge
    (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙) M
  have hreindex : TreeR.ConvergesTo
      (fun k => TreeR.ofQ (omegaEnergyOn TreeN.zero
        (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙)
        (M.cuts (M.modulus (k + j)))))
      (omegaCertifiedCutEnergySupData (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙) M).sup := by
    intro k
    obtain ⟨N, hN⟩ := hmat k
    refine ⟨N, ?_⟩
    intro n hn
    exact hN (n + j) (TreeN.le_trans hn (TreeN.le_add n j))
  let q := omegaBalancedAmplitudeNorm (TreeN.succ b) amplitude *
    inv (omegaNoteArity (TreeN.succ b))
  have hq : TreeR.ConvergesTo (fun _ : TreeN => TreeR.ofQ q) (TreeR.ofQ q) :=
    omegaRealConverges_constant (TreeR.ofQ q)
  have hm := TreeR.converges_mul hq hreindex
  have hf : (fun k => TreeR.ofQ (omegaEnergyOn TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) (C.cuts (C.modulus k)))) =
      (fun k => TreeR.ofQ q * TreeR.ofQ (omegaEnergyOn TreeN.zero
        (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙) (M.cuts (M.modulus (k + j))))) := by
    funext k
    change TreeR.ofQ (omegaEnergyOn TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
        (TreeN.succ (TreeN.succ b)) (omegaMatchedSideTailModulus b z label hl 𝟙 (k + j)))) = _
    rw [omegaBalancedCutEnergy_proportional, TreeR.ofQ_mul]
    rfl
  rw [hf] at hbal
  have hlim := TreeR.limit_unique hbal hm
  change (omegaBalancedSideEnergySupData b z label hl amplitude).sup =
    TreeR.ofQ q * (omegaCertifiedCutEnergySupData
      (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙) M).sup at hlim
  rw [omegaMatchedSide_constructedEnergy_eq_total b z label hl 𝟙 (OmegaNode.side z label hl []),
    ← TreeR.ofQ_mul] at hlim
  exact hlim

end Rootless
end LocalStar
