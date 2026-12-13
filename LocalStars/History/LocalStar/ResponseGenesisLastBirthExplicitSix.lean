module

public import LocalStar.ResponseGenesisCanonicalBirthLieNormalForm

@[expose] public section

namespace LocalStar
namespace PLie

def b23LastBirthBiv : Cliff.Biv QStar :=
  Cliff.smulB b12gFour (b22ResponseBiv q4)

def b23LastBirthCoefficients : Cliff.Biv QStar :=
  b22iDecode b23LastBirthBiv

theorem b23_last_birth_explicit_six (v : Word (Child four)) :
    b22mActualSixSum b23LastBirthCoefficients =
      b22rCanonicalLastBirth v := by
  have hK : FullLie.DoubleZero (singletonMixed q4) :=
    b13u_mixed_doubleZero q4
  have hR : FullLie.DoubleZero (b22rCanonicalLastBirth v) :=
    b22p_liegen_doubleZero (b22r_canonical_last_birth_liegen v)
  apply b22k_frame_faithful
    (b22m_actual_six_doubleZero b23LastBirthCoefficients) hR
  intro w
  calc
    b22jFrameAct (b22mActualSixSum b23LastBirthCoefficients) w =
        b22pAct (b22iSixSum b23LastBirthCoefficients) w :=
      b22n_actual_six_action b23LastBirthCoefficients w
    _ = b22pAct b23LastBirthBiv w := by
      unfold b23LastBirthCoefficients
      rw [b22o_six_right_inverse]
    _ = Cliff.smulV4 b12gFour
          (b22pAct (b22ResponseBiv q4) w) :=
      b22n_act_smul b12gFour (b22ResponseBiv q4) w
    _ = Cliff.smulV4 b12gFour
          (b22jFrameAct (singletonMixed q4) w) := by
      rw [b22j_frame_singleton q4 w]
    _ = b22jFrameAct (opSmul b12gFour (singletonMixed q4)) w :=
      (b22m_frame_smul b12gFour (singletonMixed q4) hK w).symm
    _ = b22jFrameAct (b22rCanonicalLastBirth v) w := by
      rw [b22r_canonical_last_birth_eq v]

theorem b23_last_birth_explicit_unique (v : Word (Child four))
    (c : Cliff.Biv QStar)
    (hc : b22mActualSixSum c = b22rCanonicalLastBirth v) :
    c = b23LastBirthCoefficients :=
  b22q_six_injective (hc.trans (b23_last_birth_explicit_six v).symm)

theorem b23_last_birth_normal_form (v : Word (Child four)) :
    (b22mActualSixSum b23LastBirthCoefficients = b22rCanonicalLastBirth v) ∧
    (∀ c : Cliff.Biv QStar,
      b22mActualSixSum c = b22rCanonicalLastBirth v →
        c = b23LastBirthCoefficients) :=
  ⟨b23_last_birth_explicit_six v,
    b23_last_birth_explicit_unique v⟩

end PLie
end LocalStar
