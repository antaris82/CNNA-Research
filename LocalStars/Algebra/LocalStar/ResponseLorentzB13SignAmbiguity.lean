module

public import LocalStar.ResponseLorentzB13UnitFormRejection

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13a_opposite_admissible :
    b12Admissible (opSmul (-𝟙) b12RawForm) :=
  b12Smul_admissible (-𝟙)

theorem b13a_opposite_ne_rawForm :
    opSmul (-𝟙) b12RawForm ≠ b12RawForm := by
  intro h
  have hn := congrArg b12bNormalization h
  rw [b12h_norm_smul, b12h_raw_norm] at hn
  exact two_ne_zero' (K := QStar)
    ((congrArg (fun x : QStar => x + 𝟙) hn.symm).trans (neg_add_cancel 𝟙))

theorem b13a_two_distinct_admissible :
    b12Admissible b12RawForm ∧
      b12Admissible (opSmul (-𝟙) b12RawForm) ∧
      b12RawForm ≠ opSmul (-𝟙) b12RawForm := by
  exact ⟨b12RawForm_admissible,
    b13a_opposite_admissible,
    fun h => b13a_opposite_ne_rawForm h.symm⟩

end PLie
end LocalStar
