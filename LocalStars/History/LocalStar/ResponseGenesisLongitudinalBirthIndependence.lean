module

public import LocalStar.ResponseGenesisLongitudinalBirthNonzero

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23ajW12 : Op four :=
  comm (b23aaStageQCandidate b15Stage2)
    (b23aaStageQCandidate b15Stage1)

def b23ajW23 : Op four :=
  comm (b23aaStageQCandidate b15Stage3)
    (b23aaStageQCandidate b15Stage2)

def b23ajW34 : Op four :=
  comm (b23aaStageQCandidate b15Stage4)
    (b23aaStageQCandidate b15Stage3)

theorem b23aj_comm_absent (A B : Child four → Bool)
    (old j : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙)
    (hAj : A j = false) (hBj : B j = false)
    (u : LV four) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A)
      u (LV.leaf j) = 𝟘 := by
  rw [b23ah_longitudinal_comm_entry A B old hAB hOld hCard
    u (LV.leaf j)]
  change (inv (card (K := QStar) four B) *
      inv (card (K := QStar) four B)) *
      (sigR B u * ind (A j) + -(sigR A u * ind (B j))) = 𝟘
  simp only [hAj, hBj, ind_false, mul_zero, neg_zero, add_zero]

theorem b23aj_W12_q3_zero (u : LV four) :
    b23ajW12 u (LV.leaf q3) = 𝟘 := by
  exact b23aj_comm_absent b15Stage1 b15Stage2 q1 q3
    b23x_stage12_subset rfl b23y_stage12_count rfl rfl u

theorem b23aj_W12_q4_zero (u : LV four) :
    b23ajW12 u (LV.leaf q4) = 𝟘 := by
  exact b23aj_comm_absent b15Stage1 b15Stage2 q1 q4
    b23x_stage12_subset rfl b23y_stage12_count rfl rfl u

theorem b23aj_W23_q4_zero (u : LV four) :
    b23ajW23 u (LV.leaf q4) = 𝟘 := by
  exact b23aj_comm_absent b15Stage2 b15Stage3 q1 q4
    b23x_stage23_subset rfl b23y_stage23_count rfl rfl u

theorem b23aj_W12_entry_ne_zero :
    b23ajW12 LV.center (LV.leaf q2) ≠ 𝟘 :=
  b23ai_comm_center_new_ne_zero b15Stage1 b15Stage2 q2 q1
    b23x_stage12_subset rfl b23y_stage12_count rfl rfl

theorem b23aj_W23_entry_ne_zero :
    b23ajW23 LV.center (LV.leaf q3) ≠ 𝟘 :=
  b23ai_comm_center_new_ne_zero b15Stage2 b15Stage3 q3 q1
    b23x_stage23_subset rfl b23y_stage23_count rfl rfl

theorem b23aj_W34_entry_ne_zero :
    b23ajW34 LV.center (LV.leaf q4) ≠ 𝟘 :=
  b23ai_comm_center_new_ne_zero b15Stage3 b15Stage4 q4 q1
    b15_stage3_subset rfl b23v_card_successor rfl rfl

theorem b23aj_three_independent (a b c : QStar)
    (h : opAdd (opAdd (opSmul a b23ajW12)
        (opSmul b b23ajW23))
        (opSmul c b23ajW34) = (opZero : Op four)) :
    a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 := by
  have h4 := congrArg (fun X : Op four => X LV.center (LV.leaf q4)) h
  change (a * b23ajW12 LV.center (LV.leaf q4) +
      b * b23ajW23 LV.center (LV.leaf q4)) +
      c * b23ajW34 LV.center (LV.leaf q4) = 𝟘 at h4
  simp only [b23aj_W12_q4_zero, b23aj_W23_q4_zero,
    mul_zero, add_zero, zero_add] at h4
  have hc : c = 𝟘 := by
    have hh : b23ajW34 LV.center (LV.leaf q4) * c = 𝟘 := by
      rw [mul_comm]
      exact h4
    exact eq_zero_of_mul_eq_zero' b23aj_W34_entry_ne_zero hh
  have h3 := congrArg (fun X : Op four => X LV.center (LV.leaf q3)) h
  change (a * b23ajW12 LV.center (LV.leaf q3) +
      b * b23ajW23 LV.center (LV.leaf q3)) +
      c * b23ajW34 LV.center (LV.leaf q3) = 𝟘 at h3
  simp only [b23aj_W12_q3_zero, mul_zero, zero_add,
    hc, zero_mul, add_zero] at h3
  have hb : b = 𝟘 := by
    have hh : b23ajW23 LV.center (LV.leaf q3) * b = 𝟘 := by
      rw [mul_comm]
      exact h3
    exact eq_zero_of_mul_eq_zero' b23aj_W23_entry_ne_zero hh
  have h2 := congrArg (fun X : Op four => X LV.center (LV.leaf q2)) h
  change (a * b23ajW12 LV.center (LV.leaf q2) +
      b * b23ajW23 LV.center (LV.leaf q2)) +
      c * b23ajW34 LV.center (LV.leaf q2) = 𝟘 at h2
  simp only [hb, hc, zero_mul, add_zero] at h2
  have ha : a = 𝟘 := by
    have hh : b23ajW12 LV.center (LV.leaf q2) * a = 𝟘 := by
      rw [mul_comm]
      exact h2
    exact eq_zero_of_mul_eq_zero' b23aj_W12_entry_ne_zero hh
  exact ⟨ha, hb, hc⟩

end PLie
end LocalStar
