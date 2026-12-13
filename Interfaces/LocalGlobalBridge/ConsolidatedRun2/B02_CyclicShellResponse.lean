import Rootless_Global.G585OmegaShellSymmetryScope
import Rootless_Global.G741LabelledDtNReconstruction

open ListOps

namespace LocalStar.Rootless.Run2B02

theorem cyclicShell_response_and_green
    (v : OmegaNode TreeN.zero) (a : Shell.L5) (L : List Shell.L5)
    (ha : InL a L) (hn : NodupL L) :
    let f : Shell.L5 → OmegaNode TreeN.zero := r162OmegaShellNode v
    let g : Shell.L5 → OmegaNode TreeN.zero := fun i => f (Shell.cyc5 i)
    (∀ s t, InL s L → InL t L →
      r197LabelDtN a L ha g s t = r197LabelDtN a L ha f s t) ∧
    (∀ s t, InL s L → InL t L →
      r197LabelGreen a g s t = r197LabelGreen a f s t) := by
  let f : Shell.L5 → OmegaNode TreeN.zero := r162OmegaShellNode v
  let g : Shell.L5 → OmegaNode TreeN.zero := fun i => f (Shell.cyc5 i)
  have hf : Function.Injective f := by
    intro i j h
    exact r162OmegaShellNode_injective v i j h
  have hg : Function.Injective g := by
    intro i j h
    exact Shell.cyc5_injective (hf h)
  have hd := (r197DtN_agreement_iff_terminal_distances a L ha hn g f hg hf).mpr
    (fun s t _ _ => r162OmegaShell_cyclic_isometry v s t)
  exact ⟨hd, r197DtN_agreement_green a L ha hn g f hg hf hd⟩

theorem cyclicShell_no_parent_map (v : OmegaNode TreeN.zero)
    (F : OmegaNode TreeN.zero → OmegaNode TreeN.zero)
    (hparent : ∀ w, F (omegaParent TreeN.zero w) = omegaParent TreeN.zero (F w)) :
    ¬ ∀ i : Shell.L5, F (r162OmegaShellNode v i) =
      r162OmegaShellNode v (Shell.cyc5 i) := by
  intro hext
  have hcycle : Shell.cyc5 (some q1) = some q2 := by decide
  have hchild := hext (some q1)
  rw [hcycle] at hchild
  change F (omegaStep TreeN.zero v q1.idx) = omegaStep TreeN.zero v q2.idx at hchild
  have hcenter : F v = v := calc
    F v = F (omegaParent TreeN.zero (omegaStep TreeN.zero v q1.idx)) :=
      congrArg F (omegaParent_step TreeN.zero v q1.idx).symm
    _ = omegaParent TreeN.zero (F (omegaStep TreeN.zero v q1.idx)) :=
      hparent (omegaStep TreeN.zero v q1.idx)
    _ = omegaParent TreeN.zero (omegaStep TreeN.zero v q2.idx) :=
      congrArg (omegaParent TreeN.zero) hchild
    _ = v := omegaParent_step TreeN.zero v q2.idx
  exact r162OmegaShell_cyclic_no_parent_extension v F hcenter hparent hext

#print axioms cyclicShell_response_and_green
#print axioms cyclicShell_no_parent_map

end LocalStar.Rootless.Run2B02
