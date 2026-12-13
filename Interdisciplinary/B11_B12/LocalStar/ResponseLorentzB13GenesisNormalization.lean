module

public import LocalStar.ResponseLorentzB13GenesisLorentz

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b18_history_unit_entry :
    opMul b15LastTransition b12RawForm LV.center (LV.leaf q1) = 𝟙 := by
  calc
    opMul b15LastTransition b12RawForm LV.center (LV.leaf q1) =
        b12gFour * singletonMixed q4 LV.center (LV.leaf q1) :=
      b17_last_transition_lorentz_entry _ _
    _ = b12gFour *
          (a3ProjectedInc q4 LV.center * b13c_longitudinal (LV.leaf q1) +
            b13c_longitudinal LV.center * a3ProjectedInc q4 (LV.leaf q1)) := by
      rw [b17_mixed_outer]
    _ = b12gFour * a3Quarter := by
      rw [a3_projectedInc_center, b13c_longitudinal_center,
        a3_projectedInc_leaf,
        delta_ne (𝟙 : QStar) q14]
      simp only [b13c_longitudinal_leaf, a3Quarter,
        zero_mul, zero_add, neg_mul, one_mul, neg_neg]
    _ = 𝟙 := b12g_four_mul_quarter

theorem b18_transition_normalization (G : Op four)
    (hG : b12Admissible G) :
    opMul b15LastTransition G LV.center (LV.leaf q1) =
      b12bNormalization G := by
  obtain ⟨c, hc⟩ := (b12h_target G).mp hG
  rw [hc, opMul_smul_right, b18_history_unit_entry,
    mul_one, b12h_norm_smul]

def b18HistoryCompatibility (G : Op four) : Prop :=
  opMul b15LastTransition G =
    opSmul b12gFour (singletonMixed q4)

theorem b18_raw_history_compatible :
    b18HistoryCompatibility b12RawForm :=
  b17_last_transition_lorentz

theorem b18_history_compatible_unique (G : Op four)
    (hG : b12Admissible G)
    (hH : b18HistoryCompatibility G) : G = b12RawForm := by
  have hn : b12bNormalization G = 𝟙 := by
    calc
      b12bNormalization G =
          opMul b15LastTransition G LV.center (LV.leaf q1) :=
        (b18_transition_normalization G hG).symm
      _ = b12gFour * singletonMixed q4 LV.center (LV.leaf q1) :=
        congrFun (congrFun hH LV.center) (LV.leaf q1)
      _ = opMul b15LastTransition b12RawForm LV.center (LV.leaf q1) :=
        (b17_last_transition_lorentz_entry _ _).symm
      _ = 𝟙 := b18_history_unit_entry
  exact b12h_normalization_injective G b12RawForm
    hG b12RawForm_admissible (hn.trans b12h_raw_norm.symm)

theorem b18_history_compatible_iff (G : Op four) :
    (b12Admissible G ∧ b18HistoryCompatibility G) ↔
      G = b12RawForm := by
  constructor
  · intro h
    exact b18_history_compatible_unique G h.1 h.2
  · intro h
    rw [h]
    exact ⟨b12RawForm_admissible, b18_raw_history_compatible⟩

end PLie
end LocalStar
