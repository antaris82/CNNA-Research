import Rootless_Global.G107AbstractResponseDualAlgebra

namespace LocalStar
namespace Rootless

/-- Morphism between signed potential/current isomorphisms. Compatibility
    with BOTH forward and inverse maps is explicitly required here; it is
    not inferred just from equal energy numbers. -/
structure SignedResponseMorphism
    {V D V' D' : Type}
    (R : SignedResponseIso V D)
    (S : SignedResponseIso V' D') where
  pot : V → V'
  cur : D → D'
  pot_neg : ∀ v, pot (R.negV v) = S.negV (pot v)
  cur_neg : ∀ d, cur (R.negD d) = S.negD (cur d)
  pot_to : ∀ v, cur (R.toDual v) = S.toDual (pot v)
  cur_from : ∀ d, pot (R.fromDual d) = S.fromDual (cur d)

namespace SignedResponseMorphism

variable {V D V' D' : Type}
variable {R : SignedResponseIso V D} {S : SignedResponseIso V' D'}
variable (M : SignedResponseMorphism R S)

def pairMap (p : V × D) : V' × D' := (M.pot p.1, M.cur p.2)

/-- The complex operator is natural under an explicitly compatible
    potential/current morphism. No Ω-instance is assumed. -/
theorem complex_natural (p : V × D) :
    M.pairMap (R.complex p) = S.complex (M.pairMap p) := by
  cases p with
  | mk v d =>
      change (M.pot (R.negV (R.fromDual d)), M.cur (R.toDual v)) =
        (S.negV (S.fromDual (M.cur d)), S.toDual (M.pot v))
      rw [M.pot_neg, M.cur_from, M.pot_to]

/-- The split-complex response operator obeys the same naturality law. -/
theorem split_natural (p : V × D) :
    M.pairMap (R.split p) = S.split (M.pairMap p) := by
  cases p with
  | mk v d =>
      change (M.pot (R.fromDual d), M.cur (R.toDual v)) =
        (S.fromDual (M.cur d), S.toDual (M.pot v))
      rw [M.cur_from, M.pot_to]

/-- The graph of the response is sent into the graph of the target response.
    Converse inclusion is intentionally not asserted without surjectivity. -/
theorem graph_preserved (v : V) :
    (M.pairMap (v, R.toDual v)).2 =
      S.toDual ((M.pairMap (v, R.toDual v)).1) := by
  change M.cur (R.toDual v) = S.toDual (M.pot v)
  exact M.pot_to v

end SignedResponseMorphism
end Rootless
end LocalStar
