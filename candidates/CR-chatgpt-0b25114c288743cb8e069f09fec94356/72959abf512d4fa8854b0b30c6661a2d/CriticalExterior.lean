import CriticalBoundary
import Rootless_Global.G303BalancedEnergyFormula
import Rootless_Global.G355ProjectiveDtNCylinderCurrent
import Rootless_Global.G426TrackedCylinderTrace

open CSR CRing TField TOField LocalStar LocalStar.Rootless TreeR ListOps
open CNNA.CriticalSplit CNNA.CriticalBoundary

namespace CNNA.CriticalExterior

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
variable (b : TreeN) (z : TreeZ) (l : TreeN) (hl : l ≠ o)
variable (a : TreeN → QStar)
local notation "q" => s (s b)
local notation "w" => omegaSectorCylinderWeight q
def total := (omegaBalancedSideEnergySupData b z l hl a).sup
local notation "full" => total b z l hl a

def cut (n : TreeN) := omegaEnergyOn o (omegaBalancedSidePotential (s b) z l a)
    (omegaSectorEdgeCut o (OmegaNode.side z l hl []) q n)

def rest (n : TreeN) := full + -ofQ (cut b z l hl a n)

theorem tail (n : TreeN) : rest b z l hl a n = ofQ (w n) * full := by
    let m := omegaBalancedAmplitudeNorm (s b) a * inv (omegaNoteArity (s b))
    let S := omegaMatchedSideShellTotal (s b) z l hl 𝟙
    let C := omegaMatchedSidePartialShellEnergy (s b) z l hl 𝟙 n
    have e : S + -C = w n * S := by
        unfold S C
        rw [omegaMatchedSideShellTotal_branching_residual,omegaSectorCylinderWeight_decay,
            omegaMatchedSideShellTotal,mul_left_comm (omegaNoteDecay _ _)]
    unfold rest cut total
    rw [omegaBalancedSide_global_energy_formula,omegaBalancedCutEnergy_proportional,
        omegaMatchedSide_cut_energy,← ofQ_neg,← ofQ_add,← ofQ_mul]
    change ofQ (m*S + -(m*C)) = ofQ (w n * (m*S))
    rw [← mul_neg,← left_distrib,e,mul_left_comm m]

theorem contraction (n : TreeN) :
    rest b z l hl a (s n) = ofQ (rho (s b)) * rest b z l hl a n := by
    rw [tail,tail,← weight,← weight]
    change ofQ (c34Pow (rho (s b)) n * rho (s b)) * _ = _
    rw [mul_comm _ (rho (s b)),ofQ_mul,mul_assoc]

theorem identifies (h : full ≠ 𝟘) (r : QStar)
    (hr : rest b z l hl a TreeN.one = ofQ r * full) : r = rho (s b) := by
    rw [tail,← weight] at hr
    change ofQ (𝟙 * rho (s b)) * _ = _ at hr
    rw [one_mul,mul_comm _ (full),mul_comm (ofQ r)] at hr
    exact ofQ_injective (TreeR.mul_left_cancel_of_ne h hr.symm)

theorem same_weight (n : TreeN) (u : Word (Child q)) (hu : Word.depth u = n)
    (B : OmegaFiniteSectorAmplitude b) (c : Child q) :
    rest b z l hl a n = ofQ (matrix (s b) (rho (s b)) u u) * full ∧
    omegaSectorLimitCylinderCharge b z l hl B (appL u [c]) =
        matrix (s b) (rho (s b)) u u * -omegaSectorDtNLimitOperator b B c := by
    rw [matrix,r165WordSpike_at _ _ _ rfl,omegaSectorDtNLimitOperator_firstCylinder b z l hl,
        neg_neg]
    constructor
    · rw [tail,hu,weight]
    · exact address (s b) z l hl (omegaFiniteSectorAmplitudeExtend b B) u c []

theorem energy_forces_trace (h : full ≠ 𝟘) (r : QStar)
    (hr : rest b z l hl a TreeN.one = ofQ r * full) :
    (∀ u v : Word (Child q), FinSum.sumC q (fun c => matrix (s b) r (c::u) (c::v)) =
        matrix (s b) r u v) ∧ ¬ ∃ M : QStar, ∀ n, gWordPartition (s b) r n ≤ M := by
    have ht := (compatible_iff (s b) r).mpr (identifies b z l hl a h r hr)
    exact ⟨ht,no_bulk (s b) (TreeN.zero_lt_succ _) r ht⟩

end CNNA.CriticalExterior
