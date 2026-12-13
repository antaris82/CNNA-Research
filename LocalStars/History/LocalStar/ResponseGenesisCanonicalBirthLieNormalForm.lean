module

public import LocalStar.ResponseGenesisFivepointCanonicalSix
public import LocalStar.ResponseLorentzB13GenesisHistoryZorn

@[expose] public section

namespace LocalStar
namespace PLie

def b22rCanonicalLastBirth (v : Word (Child four)) : Op four :=
  opMul
    (comm (LocalHistory.finalResp (ordHist v Zorn.ordId))
      (respR (ordSel [q3, q2, q1])))
    b12RawForm

theorem b22r_canonical_last_birth_eq (v : Word (Child four)) :
    b22rCanonicalLastBirth v =
      opSmul b12gFour (singletonMixed q4) := by
  unfold b22rCanonicalLastBirth
  exact b20_canonical_history_lorentz v

theorem b22r_raw_last_birth_liegen :
    LieGen b22mMixedFam (opMul b15LastTransition b12RawForm) := by
  rw [b17_last_transition_lorentz]
  exact LieGen.smul _ (b22m_mixed_mem q4)

theorem b22r_canonical_last_birth_liegen (v : Word (Child four)) :
    LieGen b22mMixedFam (b22rCanonicalLastBirth v) := by
  rw [b22r_canonical_last_birth_eq v]
  exact LieGen.smul _ (b22m_mixed_mem q4)

theorem b22r_lorentz_unique_six (X : Op four)
    (h : b22pLorentzDZ X) :
    ∃ c : Cliff.Biv QStar,
      b22mActualSixSum c = X ∧
      ∀ d : Cliff.Biv QStar,
        b22mActualSixSum d = X → d = c :=
  b22q_unique_six X ((b22p_liegen_iff_lorentz X).2 h)

theorem b22r_canonical_last_birth_lorentz (v : Word (Child four)) :
    b22pLorentzDZ (b22rCanonicalLastBirth v) :=
  b22p_liegen_lorentz (b22r_canonical_last_birth_liegen v)

theorem b22r_canonical_last_birth_unique_six (v : Word (Child four)) :
    ∃ c : Cliff.Biv QStar,
      b22mActualSixSum c = b22rCanonicalLastBirth v ∧
      ∀ d : Cliff.Biv QStar,
        b22mActualSixSum d = b22rCanonicalLastBirth v → d = c :=
  b22q_unique_six _ (b22r_canonical_last_birth_liegen v)

theorem b22r_canonical_last_birth_word_independent
    (v w : Word (Child four)) :
    b22rCanonicalLastBirth v = b22rCanonicalLastBirth w :=
  (b22r_canonical_last_birth_eq v).trans
    (b22r_canonical_last_birth_eq w).symm

end PLie
end LocalStar
