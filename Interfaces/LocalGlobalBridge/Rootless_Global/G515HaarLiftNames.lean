import Rootless_Global.G514LocatedEnergyPrimitiveTrace

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)

def omegaHaarRealLiftMC_edgeName (e : OmegaOrientedEdge TreeN.zero) : CSeq QStar :=
  omegaGeneralEdgeCSeq (fun n => omegaHaarFiniteLift b root (X.seq n)) X.mod
    (omegaHaarFormStage_energyCauchy b root hq hp X hX z label hl) e

theorem omegaHaarRealLiftMC_edgeName_rep (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.mkR (omegaHaarRealLiftMC_edgeName b root hq hp X hX z label hl e) =
      omegaRealEdgeDrop (omegaHaarRealLiftMC b root hq hp X hX z label hl) e := by
  rw [omegaHaarRealLiftMC_edge] <;> rfl

def omegaHaarRealLiftMC_vertexName (v : OmegaNode TreeN.zero) : CSeq QStar :=
  addSeq (omegaGeneralWalkCSeq (fun n => omegaHaarFiniteLift b root (X.seq n)) X.mod
    (omegaHaarFormStage_energyCauchy b root hq hp X hX z label hl) (omegaCanonicalDataWalk v root))
    (omegaHaarFormStageRootCSeq hq hp X)

theorem omegaHaarRealLiftMC_vertexName_rep (v : OmegaNode TreeN.zero) :
    TreeR.mkR (omegaHaarRealLiftMC_vertexName b root hq hp X hX z label hl v) =
      omegaHaarRealLiftMC b root hq hp X hX z label hl v := by
  unfold omegaHaarRealLiftMC_vertexName omegaHaarRealLiftMC omegaGeneralLimitPotential omegaGeneralWalkIntegral
  exact (TreeR.add_mk _ _).symm

end

def omegaHaarFormEnergyName {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X : MC (omegaHaarFormNorm q hq hp)) : CSeq QStar :=
  MC.pairCSeq (MC.transfer (omegaHaarEnergyForm_dom_form hq hp) X)
    (MC.transfer (omegaHaarEnergyForm_dom_form hq hp) X)

theorem omegaHaarFormEnergyName_rep {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (X : MC (omegaHaarFormNorm q hq hp)) :
    TreeR.mkR (omegaHaarFormEnergyName hq hp X) = omegaHaarFormEnergyValue hq hp (cls X) := rfl

theorem omegaHaarRealLift_hasGradientNames (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    ∃ names : OmegaOrientedEdge TreeN.zero → CSeq QStar,
      ∀ e, TreeR.mkR (names e) = omegaRealEdgeDrop (omegaHaarRealLift b root hq hp z label hl x) e := by
  induction x using Quotient.ind with
  | _ X =>
    exact ⟨omegaHaarRealLiftMC_edgeName b root hq hp (omegaHaarFormBalanceMC hq hp X)
      (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl,
      omegaHaarRealLiftMC_edgeName_rep b root hq hp (omegaHaarFormBalanceMC hq hp X)
        (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl⟩

theorem omegaHaarRealLift_hasVertexNames (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    ∃ names : OmegaNode TreeN.zero → CSeq QStar,
      ∀ v, TreeR.mkR (names v) = omegaHaarRealLift b root hq hp z label hl x v := by
  induction x using Quotient.ind with
  | _ X =>
    exact ⟨omegaHaarRealLiftMC_vertexName b root hq hp (omegaHaarFormBalanceMC hq hp X)
      (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl,
      omegaHaarRealLiftMC_vertexName_rep b root hq hp (omegaHaarFormBalanceMC hq hp X)
        (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl⟩

end Rootless
end LocalStar
