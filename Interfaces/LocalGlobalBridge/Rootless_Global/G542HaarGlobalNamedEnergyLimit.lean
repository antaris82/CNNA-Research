import Rootless_Global.G541HaarGlobalGaugeClosure
import Rootless_Global.G0j58ExplicitRationalEdgeClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

structure OmegaHaarNamedStage where
  index : OmegaHaarAnchorIndex
  stage : OmegaHaarBalancedStage index.b
  form : MC (omegaHaarStageForm index.b)
  represents : cls form = stage.val

def omegaHaarNamedStage_union (a : OmegaHaarNamedStage) : OmegaHaarGlobalDirectedUnion :=
  omegaHaarGlobalUnion_include a.index a.stage

def omegaHaarNamedStage_edgeName (a : OmegaHaarNamedStage) (e : OmegaOrientedEdge TreeN.zero) : CSeq QStar :=
  omegaHaarRealLiftMC_edgeName a.index.b a.index.root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.index.b))
    (omegaHaarFormBalanceMC (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos a.index.b)) a.form)
    (fun n => omegaHaarBalancePot_balanced (natCast_pos (TreeN.zero_lt_succ _)) (a.form.seq n))
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) e

theorem omegaHaarNamedStage_edgeName_rep (a : OmegaHaarNamedStage) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.mkR (omegaHaarNamedStage_edgeName a e) =
      omegaRealEdgeDrop (omegaHaarGlobalUnion_potential (omegaHaarNamedStage_union a)) e := by
  change TreeR.mkR (omegaHaarNamedStage_edgeName a e) =
    omegaRealEdgeDrop (omegaHaarRealLift a.index.b a.index.root (natCast_pos (TreeN.zero_lt_succ _))
      (le_of_lt (omegaHaarBranching_sub_one_pos a.index.b)) TreeZ.zeroZ (TreeN.succ TreeN.zero)
      (TreeN.succ_ne_zero TreeN.zero) a.stage.val) e
  rw [← a.represents]
  exact omegaHaarRealLiftMC_edgeName_rep a.index.b a.index.root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.index.b))
    (omegaHaarFormBalanceMC (natCast_pos (TreeN.zero_lt_succ _)) (le_of_lt (omegaHaarBranching_sub_one_pos a.index.b)) a.form)
    (fun n => omegaHaarBalancePot_balanced (natCast_pos (TreeN.zero_lt_succ _)) (a.form.seq n))
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) e

def omegaHaarNamedStage_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) : OmegaPinnedRealEnergyCarrier p :=
  omegaHaarGlobalUnion_pinned p (omegaHaarNamedStage_union a)

theorem omegaHaarNamedStage_pinned_edgeName (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.mkR (omegaHaarNamedStage_edgeName a e) = omegaRealEdgeDrop (omegaHaarNamedStage_pinned p a).potential e := by
  unfold omegaHaarNamedStage_pinned
  rw [omegaHaarGlobalUnion_pinned_edge]
  exact omegaHaarNamedStage_edgeName_rep a e

structure OmegaHaarNamedEnergyCauchy (p : OmegaNode TreeN.zero) where
  stage : TreeN → OmegaHaarNamedStage
  modulus : TreeN → TreeN
  cauchy : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedStage_pinned p (stage n)) modulus

def omegaHaarNamedEnergyStages (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) : TreeN → OmegaPinnedRealEnergyCarrier p :=
  fun n => omegaHaarNamedStage_pinned p (A.stage n)

def omegaHaarNamedEnergyPointwise (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaPinnedRealPointwiseEdgeRationalApprox (omegaHaarNamedEnergyStages p A) where
  rational := fun e n => TreeR.approxAt (omegaHaarNamedStage_edgeName (A.stage n) e) n
  close := by
    intro e n
    change TreeR.RClose (omegaRealEdgeDrop (omegaHaarNamedStage_pinned p (A.stage n)).potential e) _ _
    rw [← omegaHaarNamedStage_pinned_edgeName p (A.stage n) e]
    exact TreeR.approxAt_close _ _

def omegaHaarNamedEnergyApproxData (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaPinnedRealEdgeApproxData (omegaHaarNamedEnergyStages p A) :=
  omegaPinnedRealPointwiseEdgeApproxData _ (omegaHaarNamedEnergyPointwise p A)

def omegaHaarNamedEnergyLimit (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) : OmegaPinnedRealEnergyCarrier p :=
  omegaPinnedRealCauchyLimitCarrier (omegaHaarNamedEnergyStages p A) A.modulus A.cauchy (omegaHaarNamedEnergyApproxData p A)

theorem omegaHaarNamedEnergyLimit_strong (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaPinnedRealStrongConverges (omegaHaarNamedEnergyStages p A) (omegaHaarNamedEnergyLimit p A) :=
  omegaPinnedRealCauchyLimitCarrier_strong (omegaHaarNamedEnergyStages p A) A.modulus A.cauchy (omegaHaarNamedEnergyApproxData p A)

theorem omegaHaarNamedEnergyLimit_unique (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p)
    (L : OmegaPinnedRealEnergyCarrier p) (hL : OmegaPinnedRealStrongConverges (omegaHaarNamedEnergyStages p A) L) :
    omegaHaarNamedEnergyLimit p A = L :=
  omegaPinnedRealStrongLimit_unique _ _ _ (omegaHaarNamedEnergyLimit_strong p A) hL

theorem omegaHaarNamedEnergyLimit_approx (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaHaarGlobalGaugeApprox p (omegaHaarNamedEnergyLimit p A) := by
  intro k
  obtain ⟨N,hN⟩ := omegaHaarNamedEnergyLimit_strong p A k
  exact ⟨omegaHaarGlobalGauge_class (omegaHaarNamedStage_union (A.stage N)),hN N (TreeN.le_refl N)⟩

theorem omegaHaarNamedEnergyLimit_tailTight (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaRealTailTight (omegaHaarNamedEnergyLimit p A).potential :=
  (omegaHaarGlobalGaugeApprox_iff_tailTight p _).mp (omegaHaarNamedEnergyLimit_approx p A)

def omegaHaarNamedEnergyRebase (p t : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedEnergyCauchy t where
  stage := A.stage
  modulus := A.modulus
  cauchy := by
    intro k n m hn hm F hF
    change omegaRealEnergyOn (fun v => (omegaHaarNamedStage_pinned t (A.stage n)).potential v +
      -(omegaHaarNamedStage_pinned t (A.stage m)).potential v) F ≤ _
    unfold omegaHaarNamedStage_pinned
    rw [← omegaHaarGlobalUnion_pinned_rebase p t (omegaHaarNamedStage_union (A.stage n)),
      ← omegaHaarGlobalUnion_pinned_rebase p t (omegaHaarNamedStage_union (A.stage m)),
      omegaPinnedRealRebase_difference_energyOn]
    exact A.cauchy k n m hn hm F hF

theorem omegaHaarNamedEnergyLimit_rebase (p t : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergyLimit t (omegaHaarNamedEnergyRebase p t A) =
      omegaPinnedRealRebase (omegaHaarNamedEnergyLimit p A) t := by
  apply omegaHaarNamedEnergyLimit_unique
  have h := omegaPinnedRealStrongConverges_rebase (omegaHaarNamedEnergyStages p A)
    (omegaHaarNamedEnergyLimit p A) (omegaHaarNamedEnergyLimit_strong p A) t
  have he : omegaHaarNamedEnergyStages t (omegaHaarNamedEnergyRebase p t A) =
      fun n => omegaPinnedRealRebase (omegaHaarNamedEnergyStages p A n) t := by
    funext n
    exact (omegaHaarGlobalUnion_pinned_rebase p t (omegaHaarNamedStage_union (A.stage n))).symm
  rw [he]
  exact h

end Rootless
end LocalStar
