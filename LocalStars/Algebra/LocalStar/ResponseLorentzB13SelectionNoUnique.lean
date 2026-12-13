module

public import LocalStar.ResponseLorentzB13SignAmbiguity

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13v_no_unique_admissible :
    ¬ ∃ G : Op four, b12Admissible G ∧
      (∀ H : Op four, b12Admissible H → H = G) := by
  intro h
  obtain ⟨G, _, hu⟩ := h
  have hj : b12RawForm = G := hu b12RawForm b12RawForm_admissible
  have hm : opSmul (-𝟙) b12RawForm = G :=
    hu (opSmul (-𝟙) b12RawForm) b13a_opposite_admissible
  exact b13a_opposite_ne_rawForm (hm.trans hj.symm)

end PLie
end LocalStar
