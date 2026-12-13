module

public import LocalStar.ResponseLorentzB13UnitObstruction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13q_unit_not_admissible :
    ¬ b12Admissible (FullLie.uDZ four) := by
  intro h
  exact b13u_unit_not_invariant h.2.2

theorem b13q_unit_ne_rawForm :
    FullLie.uDZ four ≠ b12RawForm := by
  intro he
  apply b13u_unit_not_invariant
  rw [he]
  exact b12RawForm_invariant

end PLie
end LocalStar
