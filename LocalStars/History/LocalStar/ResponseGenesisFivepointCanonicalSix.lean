module

public import LocalStar.ResponseGenesisFivepointLieCharacterization

@[expose] public section

namespace LocalStar
namespace PLie

theorem b22q_six_existence {X : Op four}
    (h : LieGen b22mMixedFam X) :
    ∃ c : Cliff.Biv QStar, b22mActualSixSum c = X := by
  rcases b22p_liegen_biv h with ⟨B, hB⟩
  let c : Cliff.Biv QStar := b22iDecode B
  have hFrame : ∀ v : Cliff.V4 QStar,
      b22jFrameAct X v = b22jFrameAct (b22mActualSixSum c) v := by
    intro v
    calc
      b22jFrameAct X v = b22pAct B v := hB v
      _ = b22pAct (b22iSixSum c) v := by
        change b22pAct B v =
          b22pAct (b22iSixSum (b22iDecode B)) v
        rw [b22o_six_right_inverse]
      _ = b22jFrameAct (b22mActualSixSum c) v :=
        (b22n_actual_six_action c v).symm
  have hX : FullLie.DoubleZero X := b22p_liegen_doubleZero h
  have hc : X = b22mActualSixSum c :=
    b22k_frame_faithful hX (b22m_actual_six_doubleZero c) hFrame
  exact ⟨c, hc.symm⟩

theorem b22q_six_injective {c d : Cliff.Biv QStar}
    (h : b22mActualSixSum c = b22mActualSixSum d) : c = d := by
  have hAction : ∀ v : Cliff.V4 QStar,
      b22pAct (b22iSixSum c) v = b22pAct (b22iSixSum d) v := by
    intro v
    calc
      b22pAct (b22iSixSum c) v =
          b22jFrameAct (b22mActualSixSum c) v :=
        (b22n_actual_six_action c v).symm
      _ = b22jFrameAct (b22mActualSixSum d) v :=
        congrArg (fun X : Op four => b22jFrameAct X v) h
      _ = b22pAct (b22iSixSum d) v :=
        b22n_actual_six_action d v
  have hLin : b21LorentzBivAction (b22iSixSum c) =
      b21LorentzBivAction (b22iSixSum d) := by
    apply Cliff.LinV_ext
    intro v
    exact hAction v
  rcases b21_lorentz_biv_bijective with ⟨_, hinj, _⟩
  have hSix : b22iSixSum c = b22iSixSum d :=
    hinj (b22iSixSum c) (b22iSixSum d) hLin
  exact b22i_six_coeff_unique c d hSix

theorem b22q_liegen_iff_six (X : Op four) :
    LieGen b22mMixedFam X ↔
      ∃ c : Cliff.Biv QStar, b22mActualSixSum c = X := by
  constructor
  · intro h
    exact b22q_six_existence h
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact b22m_actual_six_mem c

theorem b22q_unique_six (X : Op four)
    (h : LieGen b22mMixedFam X) :
    ∃ c : Cliff.Biv QStar,
      b22mActualSixSum c = X ∧
      ∀ d : Cliff.Biv QStar,
        b22mActualSixSum d = X → d = c := by
  rcases b22q_six_existence h with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  intro d hd
  exact b22q_six_injective (hd.trans hc.symm)

end PLie
end LocalStar
