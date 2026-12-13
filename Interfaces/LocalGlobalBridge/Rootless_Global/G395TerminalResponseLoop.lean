import Rootless_Global.G204HistoryDtNOrderObstruction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

structure OmegaTerminalConfiguration (a : OmegaNode TreeN.zero) where
  terminals : List (OmegaNode TreeN.zero)
  containsAnchor : InL a terminals

def omegaTerminalConfigurationDtN {a : OmegaNode TreeN.zero}
    (s : OmegaTerminalConfiguration a) : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar :=
  omegaFiniteDtNMatrix a s.terminals s.containsAnchor

def omegaTerminalConfigurationInsert {a : OmegaNode TreeN.zero}
    (s : OmegaTerminalConfiguration a) (v : OmegaNode TreeN.zero) : OmegaTerminalConfiguration a :=
  ⟨v :: s.terminals, Or.inr s.containsAnchor⟩

structure OmegaTerminalInsertion (a : OmegaNode TreeN.zero) where
  original : OmegaTerminalConfiguration a
  added : OmegaNode TreeN.zero

def omegaTerminalInsertionAfter {a : OmegaNode TreeN.zero}
    (t : OmegaTerminalInsertion a) : OmegaTerminalConfiguration a :=
  omegaTerminalConfigurationInsert t.original t.added

def omegaTerminalInsertionUndo {a : OmegaNode TreeN.zero}
    (t : OmegaTerminalInsertion a) : OmegaTerminalConfiguration a := t.original

theorem omegaTerminalInsertion_response_loop {a : OmegaNode TreeN.zero}
    (t : OmegaTerminalInsertion a) :
    omegaTerminalConfigurationDtN (omegaTerminalInsertionUndo t) =
      omegaTerminalConfigurationDtN t.original := rfl

def omegaTerminalSingleton (a : OmegaNode TreeN.zero) : OmegaTerminalConfiguration a :=
  ⟨[a], Or.inl rfl⟩

theorem omegaTerminalSingleton_diagonal (a : OmegaNode TreeN.zero) :
    omegaTerminalConfigurationDtN (omegaTerminalSingleton a) a a = 𝟘 := by
  exact omegaFiniteDtNMatrixSpec_singleton_zero a _
    (omegaFiniteDtNMatrix_correct a [a] (Or.inl rfl))

theorem omegaTerminalSingleton_insert_positive (a b : OmegaNode TreeN.zero)
    (hne : a ≠ b) :
    𝟘 < omegaTerminalConfigurationDtN
      (omegaTerminalConfigurationInsert (omegaTerminalSingleton a) b) a a := by
  exact omegaFiniteDtNMatrix_positive a [b, a] (Or.inr (Or.inl rfl)) a b
    (Or.inr (Or.inl rfl)) (Or.inl rfl) hne

theorem omegaTerminalSingleton_insert_response_changed (a b : OmegaNode TreeN.zero)
    (hne : a ≠ b) :
    omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert (omegaTerminalSingleton a) b) ≠
      omegaTerminalConfigurationDtN (omegaTerminalSingleton a) := by
  intro h
  have he := congrArg (fun M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar => M a a) h
  rw [omegaTerminalSingleton_diagonal] at he
  have hp := omegaTerminalSingleton_insert_positive a b hne
  rw [he] at hp
  exact TOField.lt_irrefl 𝟘 hp

theorem omegaTerminalInsertion_two_orders {a : OmegaNode TreeN.zero}
    (s : OmegaTerminalConfiguration a) (v w : OmegaNode TreeN.zero) :
    omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert (omegaTerminalConfigurationInsert s v) w) =
      omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert (omegaTerminalConfigurationInsert s w) v) :=
  omegaActiveHistory_DtN_order a s.terminals s.containsAnchor v w

theorem omegaTerminalResponse_nontrivial_closed_experiment (a b : OmegaNode TreeN.zero)
    (hne : a ≠ b) :
    ∃ t : OmegaTerminalInsertion a,
      omegaTerminalConfigurationDtN (omegaTerminalInsertionAfter t) ≠
        omegaTerminalConfigurationDtN t.original ∧
      omegaTerminalConfigurationDtN (omegaTerminalInsertionUndo t) =
        omegaTerminalConfigurationDtN t.original := by
  refine ⟨⟨omegaTerminalSingleton a, b⟩, ?_, rfl⟩
  exact omegaTerminalSingleton_insert_response_changed a b hne

theorem omegaTerminalResponse_primitiveEdge_closed_experiment
    (a : OmegaNode TreeN.zero) (c : TreeN) :
    ∃ t : OmegaTerminalInsertion a,
      t.added = omegaStep TreeN.zero a c ∧
      omegaTerminalConfigurationDtN (omegaTerminalInsertionAfter t) ≠
        omegaTerminalConfigurationDtN t.original ∧
      omegaTerminalConfigurationDtN (omegaTerminalInsertionUndo t) =
        omegaTerminalConfigurationDtN t.original := by
  have hne : a ≠ omegaStep TreeN.zero a c := by
    intro h
    exact omegaHeight_step_ne TreeN.zero a c (congrArg (omegaHeight TreeN.zero) h.symm)
  exact ⟨⟨omegaTerminalSingleton a, omegaStep TreeN.zero a c⟩, rfl,
    omegaTerminalSingleton_insert_response_changed a _ hne, rfl⟩

end Rootless
end LocalStar
