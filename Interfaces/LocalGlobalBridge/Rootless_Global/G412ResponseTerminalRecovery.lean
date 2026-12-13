import Rootless_Global.G401ResponsePredecessorObstruction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteDtNMatrix_terminal_iff_diagonal_pos
    (a : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (b : OmegaNode TreeN.zero) (hb : InL b vs) (hab : a ≠ b)
    (x : OmegaNode TreeN.zero) :
    InL x vs ↔ 𝟘 < omegaFiniteDtNMatrix a vs ha x x := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  constructor
  · intro hx
    by_cases he : x = a
    · subst x
      exact omegaFiniteDtNMatrix_positive a vs ha a b ha hb hab
    · exact omegaFiniteDtNMatrix_positive a vs ha x a hx ha he
  · intro hp
    cases hx : memB x vs with
    | true => exact (memB_iff x vs).mp hx
    | false =>
      have hn := (memB_false_iff x vs).mp hx
      rw [omegaFiniteDtNMatrix_inactive_column_zero a vs ha x x hn] at hp
      exact (TOField.lt_irrefl 𝟘 hp).elim

theorem omegaFiniteDtNMatrix_eq_iff_terminalSet
    (a : OmegaNode TreeN.zero) (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL a vs) (ha' : InL a ws)
    (b c : OmegaNode TreeN.zero) (hb : InL b vs) (hc : InL c ws)
    (hab : a ≠ b) (hac : a ≠ c) :
    omegaFiniteDtNMatrix a vs ha = omegaFiniteDtNMatrix a ws ha' ↔
      ∀ x, InL x vs ↔ InL x ws := by
  constructor
  · intro h x
    rw [omegaFiniteDtNMatrix_terminal_iff_diagonal_pos a vs ha b hb hab x,
      omegaFiniteDtNMatrix_terminal_iff_diagonal_pos a ws ha' c hc hac x,h]
  · intro h
    exact omegaFiniteDtNMatrix_terminalSet_congr a vs ws ha h

theorem omegaTerminalConfiguration_insert_changes_iff
    {a : OmegaNode TreeN.zero} (s : OmegaTerminalConfiguration a)
    (b : OmegaNode TreeN.zero) (hb : InL b s.terminals) (hab : a ≠ b)
    (x : OmegaNode TreeN.zero) :
    omegaTerminalConfigurationDtN (omegaTerminalConfigurationInsert s x) ≠
      omegaTerminalConfigurationDtN s ↔ ¬ InL x s.terminals := by
  have he := omegaFiniteDtNMatrix_eq_iff_terminalSet a (x::s.terminals) s.terminals
    (Or.inr s.containsAnchor) s.containsAnchor b b (Or.inr hb) hb hab hab
  constructor
  · intro h hx
    apply h
    apply he.mpr
    intro y
    constructor
    · intro hy
      cases hy with
      | inl hy => rw [hy]; exact hx
      | inr hy => exact hy
    · exact Or.inr
  · intro hx h
    exact hx ((he.mp h x).mp (Or.inl rfl))

end Rootless
end LocalStar
