module

public import LocalStar.ResponseLorentzB13GenesisNormalization
public import LocalStar.ResponseLorentzB13SignAmbiguity

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b19HistoricScalar (G : Op four) : QStar :=
  opMul b15LastTransition G LV.center (LV.leaf q1)

theorem b19_historic_scalar_eq_normalization (G : Op four)
    (hG : b12Admissible G) :
    b19HistoricScalar G = b12bNormalization G :=
  b18_transition_normalization G hG

theorem b19_historic_scalar_smul (c : QStar) :
    b19HistoricScalar (opSmul c b12RawForm) = c := by
  calc
    b19HistoricScalar (opSmul c b12RawForm) =
        b12bNormalization (opSmul c b12RawForm) :=
      b19_historic_scalar_eq_normalization _ (b12Smul_admissible c)
    _ = c := b12h_norm_smul c

theorem b19_historic_scalar_injective (G H : Op four)
    (hG : b12Admissible G) (hH : b12Admissible H)
    (he : b19HistoricScalar G = b19HistoricScalar H) : G = H := by
  apply b12h_normalization_injective G H hG hH
  calc
    b12bNormalization G = b19HistoricScalar G :=
      (b19_historic_scalar_eq_normalization G hG).symm
    _ = b19HistoricScalar H := he
    _ = b12bNormalization H :=
      b19_historic_scalar_eq_normalization H hH

theorem b19_opposite_not_history_compatible :
    ¬ b18HistoryCompatibility (opSmul (-𝟙) b12RawForm) := by
  intro hh
  exact b13a_opposite_ne_rawForm
    (b18_history_compatible_unique _ b13a_opposite_admissible hh)

theorem b19_admissibility_does_not_force_history_compatibility :
    ¬ ∀ G : Op four,
      b12Admissible G → b18HistoryCompatibility G := by
  intro h
  exact b19_opposite_not_history_compatible
    (h _ b13a_opposite_admissible)

end PLie
end LocalStar
