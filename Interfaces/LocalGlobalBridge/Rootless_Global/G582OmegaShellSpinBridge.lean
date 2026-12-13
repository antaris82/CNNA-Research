import Rootless_Global.G212ObserverGreenMetric
import Rootless_Global.G48ComputedDistanceCovariance
import LocalStar.CliffordShell

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

theorem r161ParentChild_distance (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaComputedDistance (omegaParent TreeN.zero v) (omegaStep TreeN.zero v c) = TreeN.succ TreeN.one := by
  let p : OmegaConfluentPath (omegaParent TreeN.zero v) (omegaStep TreeN.zero v c) :=
    ⟨omegaParent TreeN.zero v, TreeN.zero, TreeN.succ TreeN.one, rfl,
      omegaParentIter_step TreeN.zero v c TreeN.one, fun _ h _ => h⟩
  rw [omegaComputedDistance_certificateIndependent _ _ p]
  rfl

theorem r161Sibling_distance (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d) :
    omegaComputedDistance (omegaStep TreeN.zero v c) (omegaStep TreeN.zero v d) = TreeN.succ TreeN.one := by
  have hmin : ∀ root, OmegaInCone TreeN.zero root (omegaStep TreeN.zero v c) →
      OmegaInCone TreeN.zero root (omegaStep TreeN.zero v d) → OmegaInCone TreeN.zero root v := by
    intro root hc hd
    cases omega_inCone_step_back_or_root TreeN.zero root v c hc with
    | inl h => exact h
    | inr h =>
      cases omega_inCone_step_back_or_root TreeN.zero root v d hd with
      | inl h' => exact h'
      | inr h' => exact (hcd (omega_child_edge_unique TreeN.zero (h.trans h'.symm)).2).elim
  let p : OmegaConfluentPath (omegaStep TreeN.zero v c) (omegaStep TreeN.zero v d) :=
    ⟨v, TreeN.one, TreeN.one, omegaParent_step TreeN.zero v c, omegaParent_step TreeN.zero v d, hmin⟩
  rw [omegaComputedDistance_certificateIndependent _ _ p]
  rfl

theorem r161Cast_two : natCast (K := QStar) (TreeN.succ TreeN.one) = 𝟙 + 𝟙 := by
  change (𝟙 : QStar) + (𝟙 + 𝟘) = 𝟙 + 𝟙
  rw [add_zero]

theorem r161ShellGreen_entry {b : TreeN} (v : OmegaNode TreeN.zero) (i j : Child b) :
    omegaGreenUnitColumn (omegaParent TreeN.zero v) (omegaStep TreeN.zero v i.idx)
      (omegaStep TreeN.zero v j.idx) = delta j (𝟙 : QStar) i + 𝟙 := by
  by_cases h : i = j
  · subst j
    rw [omegaGreen_diagonal_unconditional, r161ParentChild_distance, r161Cast_two, delta_self]
  · have hi : i.idx ≠ j.idx := fun he => h (Child.ext he)
    rw [omegaGreen_three_distance, r161ParentChild_distance v i.idx,
      r161ParentChild_distance v j.idx, r161Sibling_distance v i.idx j.idx hi,
      r161Cast_two, delta_ne _ h, zero_add, CRing.add_sub_cancel_right]
    exact LocalStar.inv_mul_self (LocalStar.two_ne_zero' (K := QStar))

def r161OmegaShellGram {b : TreeN} (v : OmegaNode TreeN.zero) (a z : Child b → QStar) : QStar :=
  sumC b (fun i => a i * sumC b (fun j =>
    omegaGreenUnitColumn (omegaParent TreeN.zero v) (omegaStep TreeN.zero v i.idx)
      (omegaStep TreeN.zero v j.idx) * z j))

theorem r161OmegaShellGram_eq_local {b : TreeN} (v : OmegaNode TreeN.zero) (a z : Child b → QStar) :
    r161OmegaShellGram v a z = Shell.gramQuad a z := by
  unfold r161OmegaShellGram Shell.gramQuad
  exact sumC_congr fun i => congrArg (HMul.hMul (a i)) (sumC_congr fun j => by rw [r161ShellGreen_entry])

theorem r161OmegaShell_clifford_square (v : OmegaNode TreeN.zero) (a : Child four → QStar) :
    Cliff.LS.mul (Cliff.phi a) (Cliff.phi a) = Cliff.LS.scal (r161OmegaShellGram v a a) := by
  rw [r161OmegaShellGram_eq_local]
  exact Cliff.phi_sq a

theorem r161OmegaShell_clifford_polar (v : OmegaNode TreeN.zero) (a z : Child four → QStar) :
    Cliff.LS.add (Cliff.LS.mul (Cliff.phi a) (Cliff.phi z)) (Cliff.LS.mul (Cliff.phi z) (Cliff.phi a)) =
      Cliff.LS.scal ((𝟙 + 𝟙) * r161OmegaShellGram v a z) := by
  rw [r161OmegaShellGram_eq_local]
  exact Cliff.phi_polar a z

theorem r161ShellCoxeter_greenIsometry (v : OmegaNode TreeN.zero) (a z : Child four → QStar) :
    r161OmegaShellGram v (Cliff.coxF a) (Cliff.coxF z) = r161OmegaShellGram v a z := by
  calc
    r161OmegaShellGram v (Cliff.coxF a) (Cliff.coxF z) =
        Shell.odot (Shell.shellZ (Cliff.coxF a)) (Shell.shellZ (Cliff.coxF z)) := by
      rw [r161OmegaShellGram_eq_local, Shell.odot_shellZ]
    _ = Shell.odot (Shell.cox (Shell.shellZ a)) (Shell.cox (Shell.shellZ z)) := by
      rw [Cliff.shellZ_coxF a, Cliff.shellZ_coxF z]
    _ = Shell.odot (Shell.shellZ a) (Shell.shellZ z) := Shell.odot_cox _ _
    _ = r161OmegaShellGram v a z := by rw [Shell.odot_shellZ, r161OmegaShellGram_eq_local]

theorem r161ShellSpin_greenAction (v : OmegaNode TreeN.zero) (a z : Child four → QStar) :
    Cliff.LS.mul (Cliff.LS.mul Cliff.uS (Cliff.phi a)) (Cliff.uPow9 𝟘 𝟙 Quat.h2) = Cliff.phi (Cliff.coxF a) ∧
      r161OmegaShellGram v (Cliff.coxF a) (Cliff.coxF z) = r161OmegaShellGram v a z :=
  ⟨Cliff.conj_phi a, r161ShellCoxeter_greenIsometry v a z⟩

theorem r161Parent_ne_child (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaParent TreeN.zero v ≠ omegaStep TreeN.zero v c := by
  intro h
  apply omega_not_inCone_child_parent TreeN.zero v c
  rw [← h]
  exact ⟨[omegaIncoming TreeN.zero v], omegaStep_parent TreeN.zero v⟩

theorem r161ParentPreserving_no_shell_swap (v : OmegaNode TreeN.zero) (c : TreeN)
    (F : OmegaNode TreeN.zero → OmegaNode TreeN.zero)
    (hf : F v = v) (hp : ∀ w, F (omegaParent TreeN.zero w) = omegaParent TreeN.zero (F w)) :
    F (omegaParent TreeN.zero v) ≠ omegaStep TreeN.zero v c := by
  rw [hp v, hf]
  exact r161Parent_ne_child v c

end Rootless
end LocalStar
