import Rootless_Global.G270BalancedEnergy
import Rootless_Global.G208PrimitiveCutTailDensity
import Rootless_Global.G0j43TrackedRationalEnergyBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- A concrete tracked rational energy-Cauchy object obtained from the
    *actual* globally harmonic Omega dipole and its certified primitive
    edge cuts. All moduli are supplied by R95, not inferred from a bare
    global bounded-energy assumption. -/
def omegaSectorDipoleTrackedData
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero) : OmegaTrackedRationalEnergyData :=
  omegaPrimitiveCutTrackedData anchor
    (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
    (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
      (TreeN.succ (TreeN.succ b)))
    (omegaSectorEdgeCut_nodup _ _ _)
    (omegaSectorEdgeCut_nested _ _ _)
    (omegaMatchedSideTailModulus b z label hl 𝟙)
    (omegaSectorDipole_tail_modulus b z label hl)

/-- The rational stages of the tracked object are the concrete primitive
    finite-cut truncations, not an abstract approximating sequence. -/
theorem omegaSectorDipoleTrackedData_stage
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero) (n : TreeN) :
    (omegaSectorDipoleTrackedData b z label hl anchor).potential n =
      omegaFiniteCutTruncation anchor
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
          (TreeN.succ (TreeN.succ b)) n)
        (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) := rfl

/-- R95 supplies a genuine modulus-indexed Cauchy certificate, including
    the uniform bound on all finite primitive edge samples. -/
theorem omegaSectorDipoleTrackedData_cauchy
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero) :
    OmegaGeneralEnergyCauchy
      (omegaSectorDipoleTrackedData b z label hl anchor).potential
      (omegaSectorDipoleTrackedData b z label hl anchor).modulus :=
  (omegaSectorDipoleTrackedData b z label hl anchor).cauchy

/-- The existing real tracked-completion machinery now applies directly
    to the harmonic dipole; this is a genuine strong *finite-sample*
    convergence statement, not a statement that all bounded-energy
    potentials come equipped with such a modulus. -/
theorem omegaSectorDipoleTrackedLimit_strong
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero)
    (k n : TreeN)
    (hn : TreeN.PathLE
      ((omegaSectorDipoleTrackedData b z label hl anchor).modulus k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn
      (omegaTrackedRationalLimitDifference
        (omegaSectorDipoleTrackedData b z label hl anchor) anchor n) F ≤
      TreeR.ofQ (eps (K := QStar) k) :=
  omegaTrackedRationalLimit_strongEnergy
    (omegaSectorDipoleTrackedData b z label hl anchor) anchor k n hn F hF

/-- The real completion is pinned at the declared observation anchor. -/
theorem omegaSectorDipoleTrackedLimit_gauge
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero) :
    (omegaTrackedRationalLimit
      (omegaSectorDipoleTrackedData b z label hl anchor) anchor).potential anchor = 𝟘 :=
  omegaTrackedRationalLimit_gauge
    (omegaSectorDipoleTrackedData b z label hl anchor) anchor

end Rootless
end LocalStar
