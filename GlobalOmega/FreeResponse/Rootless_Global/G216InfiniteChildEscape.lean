import Rootless_Global.G0j2GlobalEnergyCore
import TreeAnalysis.PathMax

open ListOps

namespace LocalStar
namespace Rootless

def omegaFiniteChildBound : List TreeN → TreeN
  | [] => TreeN.zero
  | c :: cs => TreeN.maxN c (omegaFiniteChildBound cs)

theorem omegaFiniteChildBound_spec
    (cs : List TreeN) :
    ∀ c, InL c cs → TreeN.PathLE c (omegaFiniteChildBound cs) := by
  induction cs with
  | nil =>
      intro c h
      exact h.elim
  | cons d ds ih =>
      intro c h
      change TreeN.PathLE c (TreeN.maxN d (omegaFiniteChildBound ds))
      cases h with
      | inl he =>
          subst c
          exact TreeN.le_maxN_left d (omegaFiniteChildBound ds)
      | inr h =>
          exact TreeN.le_trans (ih c h)
            (TreeN.le_maxN_right d (omegaFiniteChildBound ds))

def omegaFreshChildLabel (cs : List TreeN) : TreeN :=
  TreeN.succ (omegaFiniteChildBound cs)

theorem omegaFreshChildLabel_not_mem
    (cs : List TreeN) :
    ¬ InL (omegaFreshChildLabel cs) cs := by
  intro h
  have hb := omegaFiniteChildBound_spec cs (omegaFreshChildLabel cs) h
  have hs : TreeN.PathLT (omegaFreshChildLabel cs) (omegaFreshChildLabel cs) :=
    TreeN.lt_succ_of_le hb
  exact TreeN.lt_irrefl _ hs

theorem omegaFiniteSiblingLayer_misses_child
    (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    ∃ c : TreeN,
      ¬ InL (omegaStep TreeN.zero v c)
        (mapL (fun d => omegaStep TreeN.zero v d) cs) := by
  let c := omegaFreshChildLabel cs
  refine ⟨c, ?_⟩
  intro hmem
  obtain ⟨d, hd, heq⟩ := inL_mapL_inv hmem
  have hcd : c = d := by
    have hh := congrArg (omegaIncoming TreeN.zero) heq
    rw [omegaIncoming_step, omegaIncoming_step] at hh
    exact hh
  have hcontr : InL (omegaFreshChildLabel cs) cs := by
    change InL c cs
    rw [hcd]
    exact hd
  exact omegaFreshChildLabel_not_mem cs hcontr

end Rootless
end LocalStar
