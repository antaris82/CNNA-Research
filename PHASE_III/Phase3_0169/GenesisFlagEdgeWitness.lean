import Phase3_0164.GenesisFlagCoupling
import Rootless_Global.G699HaarFiniteResponseCommutant

open CSR CRing TField TreeR
namespace LocalStar.Rootless

open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize

def ffFlagEdgeWitness (o u : N) (p c : TreeN) : OmegaHaarNamedEnergyCompletion o :=
  P o ⟨u,p⟩ (r163EdgeUnit o (u,c))

theorem ff_flag_edge_nested_gram (o u : N) (r p c : TreeN) (h : TreeN.PathLE r p) :
    B o (ffFlagEdgeWitness o u r c) (ffFlagEdgeWitness o u p c) =
      B o (ffFlagEdgeWitness o u r c) (ffFlagEdgeWitness o u r c) := by
  have ha : OmegaHaarAnchorLE ⟨u,r⟩ ⟨u,p⟩ := ⟨h,.origin⟩
  unfold ffFlagEdgeWitness
  let e := r163EdgeUnit o (u,c)
  calc
    B o (P o ⟨u,r⟩ e) (P o ⟨u,p⟩ e) = B o e (P o ⟨u,r⟩ (P o ⟨u,p⟩ e)) :=
      omegaHaarCompletion_reminimize_selfAdjoint o ⟨u,r⟩ e _
    _ = B o e (P o ⟨u,r⟩ e) := congrArg (B o e) (omegaHaarCompletion_reminimize_nested_down o _ _ ha e)
    _ = B o (P o ⟨u,r⟩ e) (P o ⟨u,r⟩ e) := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]

theorem ff_flag_edge_own_energy (o u : N) (p : TreeN) (c : Child (r248Arity p)) :
    B o (ffFlagEdgeWitness o u p c.idx) (ffFlagEdgeWitness o u p c.idx) =
      TreeR.ofQ ((𝟙 + -inv (r249P p)) * (𝟙 + -inv (r249P p))) := by
  unfold ffFlagEdgeWitness
  rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem,
    r183RootProjectorEntry,pt_self]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_flag_edge_nested_gram
#print axioms LocalStar.Rootless.ff_flag_edge_own_energy
