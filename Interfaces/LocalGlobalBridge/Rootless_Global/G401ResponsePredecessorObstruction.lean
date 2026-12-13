import Rootless_Global.G395TerminalResponseLoop
import Rootless_Global.G177PairDtNMatrixRows

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteDtNMatrix_inactive_column_zero (a : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs) (x y : OmegaNode TreeN.zero)
    (hy : ¬ InL y vs) : omegaFiniteDtNMatrix a vs ha x y = 𝟘 := by
  unfold omegaFiniteDtNMatrix
  apply omegaCurrentValue_constant_test_zero a vs ha (omegaTerminalImpulse x) (omegaTerminalImpulse y) 𝟘
  intro v hv
  exact omegaTerminalImpulse_other y v (fun h => hy (h ▸ hv))

theorem omegaTerminalConfiguration_inactive_diagonal_zero {a : OmegaNode TreeN.zero}
    (s : OmegaTerminalConfiguration a) (x : OmegaNode TreeN.zero) (hx : ¬ InL x s.terminals) :
    omegaTerminalConfigurationDtN s x x = 𝟘 :=
  omegaFiniteDtNMatrix_inactive_column_zero a s.terminals s.containsAnchor x x hx

theorem omegaTerminalPair_predecessors_distinct (a b c : OmegaNode TreeN.zero)
    (hab : a ≠ b) (hbc : b ≠ c) :
    omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert (omegaTerminalSingleton a) b) ≠
      omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert (omegaTerminalSingleton a) c) := by
  intro he
  have hd := congrArg (fun M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar => M b b) he
  have hb : 𝟘 < omegaTerminalConfigurationDtN
      (omegaTerminalConfigurationInsert (omegaTerminalSingleton a) b) b b := by
    exact omegaFiniteDtNMatrix_positive a [b,a] (Or.inr (Or.inl rfl)) b a
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Ne.symm hab)
  have hz := omegaTerminalConfiguration_inactive_diagonal_zero
    (omegaTerminalConfigurationInsert (omegaTerminalSingleton a) c) b (by
      intro h
      change InL b [c,a] at h
      cases h with
      | inl h => exact (hbc h).elim
      | inr h =>
        cases h with
        | inl h => exact (hab h.symm).elim
        | inr h => exact h.elim)
  rw [hd,hz] at hb
  exact TOField.lt_irrefl 𝟘 hb

theorem omegaTerminalPair_same_final_distinct_predecessors (a b c : OmegaNode TreeN.zero)
    (hab : a ≠ b) (hbc : b ≠ c) :
    let s := omegaTerminalSingleton a
    let sb := omegaTerminalConfigurationInsert s b
    let sc := omegaTerminalConfigurationInsert s c
    omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert sb c) =
      omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert sc b) ∧
    omegaTerminalConfigurationDtN sb ≠ omegaTerminalConfigurationDtN sc := by
  exact ⟨omegaTerminalInsertion_two_orders (omegaTerminalSingleton a) b c,
    omegaTerminalPair_predecessors_distinct a b c hab hbc⟩

theorem omegaTerminalResponse_no_predecessor_decoder (a b c : OmegaNode TreeN.zero)
    (hab : a ≠ b) (hbc : b ≠ c) :
    let s := omegaTerminalSingleton a
    let sb := omegaTerminalConfigurationInsert s b
    let sc := omegaTerminalConfigurationInsert s c
    ¬ ∃ undo : (OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar) →
        (OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar),
      undo (omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert sb c)) = omegaTerminalConfigurationDtN sb ∧
      undo (omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert sc b)) = omegaTerminalConfigurationDtN sc := by
  dsimp only
  intro h
  obtain ⟨undo,hb,hc⟩ := h
  obtain ⟨hfinal,hpred⟩ := omegaTerminalPair_same_final_distinct_predecessors a b c hab hbc
  exact hpred (hb.symm.trans ((congrArg undo hfinal).trans hc))

end Rootless
end LocalStar
