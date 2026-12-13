import Rootless_Global.G206MonotoneModulusScope

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaDistinctChildOutsidePair
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    ∃ x : OmegaNode TreeN.zero, x ≠ v ∧ x ≠ omegaStep TreeN.zero v c := by
  let d := TreeN.succ c
  refine ⟨omegaStep TreeN.zero v d, ?_, ?_⟩
  · intro h
    apply omegaHeight_step_ne TreeN.zero v d
    exact congrArg (omegaHeight TreeN.zero) h
  · intro h
    have hd : d = c := by
      have hh := congrArg (omegaIncoming TreeN.zero) h
      rw [omegaIncoming_step, omegaIncoming_step] at hh
      exact hh
    change TreeN.succ c = c at hd
    have hh : TreeN.PathLT c c := by
      have hs := TreeN.lt_succ_self c
      rw [hd] at hs
      exact hs
    exact TreeN.lt_irrefl c hh

theorem omegaTwoVertexTerminalFamily_not_cofinal
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (terminals : TreeN → List (OmegaNode TreeN.zero))
    (hlimited : ∀ n x, InL x (terminals n) →
      x = v ∨ x = omegaStep TreeN.zero v c) :
    ¬ (∀ x, ∃ n, InL x (terminals n)) := by
  obtain ⟨x, hxv, hxc⟩ := omegaDistinctChildOutsidePair v c
  intro hcofinal
  obtain ⟨n, hn⟩ := hcofinal x
  cases hlimited n x hn with
  | inl h => exact hxv h
  | inr h => exact hxc h

theorem omegaDelayedTerminals_not_cofinal
    (p : TreeN → Bool) (v : OmegaNode TreeN.zero) (c : TreeN) :
    ¬ (∀ x, ∃ n, InL x (omegaDelayedTerminals p v c n)) := by
  apply omegaTwoVertexTerminalFamily_not_cofinal v c
  intro n x hx
  unfold omegaDelayedTerminals at hx
  split at hx
  · cases hx with
    | inl h => exact Or.inl h
    | inr h =>
      cases h with
      | inl h => exact Or.inr h
      | inr h => exact False.elim h
  · cases hx with
    | inl h => exact Or.inl h
    | inr h => exact False.elim h

end Rootless
end LocalStar
