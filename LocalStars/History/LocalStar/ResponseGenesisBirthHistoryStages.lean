module

public import LocalStar.ResponseGenesisBirthInnovationHistorical

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23xOldMean {b : TreeN} (A : Child b → Bool) (i : Child b) : QStar :=
  ind (A i) * inv (card (K := QStar) b A)

def b23xInnovation {b : TreeN} (A : Child b → Bool)
    (n i : Child b) : QStar :=
  ind (single n i) + -b23xOldMean A i

theorem b23x_historical_general {b : TreeN}
    (A B : Child b → Bool) (n old : Child b)
    (hAB : ∀ i, A i = true → B i = true)
    (hBirth : (fun i : Child b => B i && !A i) = single n)
    (hOld : A old = true) (i j : Child b) :
    comm (respR B) (respR A) (LV.leaf i) (LV.leaf j) =
      card (K := QStar) b A *
        (b23xInnovation A n i * b23xOldMean A j +
          -(b23xOldMean A i * b23xInnovation A n j)) := by
  rw [comm_respR_wedge_nested hAB (LV.leaf i) (LV.leaf j), hBirth]
  change ind (single n i) * ind (A j) +
      -(ind (A i) * ind (single n j)) =
    card (K := QStar) b A *
      ((ind (single n i) + -(ind (A i) * inv (card (K := QStar) b A))) *
          (ind (A j) * inv (card (K := QStar) b A)) +
        -((ind (A i) * inv (card (K := QStar) b A)) *
          (ind (single n j) + -(ind (A j) * inv (card (K := QStar) b A)))))
  exact b23w_historical_ring
    (ind (single n i)) (ind (A i))
    (ind (single n j)) (ind (A j))
    (card (K := QStar) b A) (inv (card (K := QStar) b A))
    (mul_inv_self (card_ne_zero (K := QStar) hOld))

theorem b23x_stage12_subset (i : Child four)
    (hi : b15Stage1 i = true) : b15Stage2 i = true := by
  change (b15Stage1 i || single q2 i) = true
  rw [hi]
  rfl

theorem b23x_stage23_subset (i : Child four)
    (hi : b15Stage2 i = true) : b15Stage3 i = true := by
  change (b15Stage2 i || single q3 i) = true
  rw [hi]
  rfl

theorem b23x_stage12_birth :
    (fun i : Child four => b15Stage2 i && !b15Stage1 i) = single q2 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b23x_stage23_birth :
    (fun i : Child four => b15Stage3 i && !b15Stage2 i) = single q3 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b23x_historical_stage12 (i j : Child four) :
    comm (respR b15Stage2) (respR b15Stage1) (LV.leaf i) (LV.leaf j) =
      card (K := QStar) four b15Stage1 *
        (b23xInnovation b15Stage1 q2 i * b23xOldMean b15Stage1 j +
          -(b23xOldMean b15Stage1 i * b23xInnovation b15Stage1 q2 j)) := by
  exact b23x_historical_general b15Stage1 b15Stage2 q2 q1
    b23x_stage12_subset b23x_stage12_birth rfl i j

theorem b23x_historical_stage23 (i j : Child four) :
    comm (respR b15Stage3) (respR b15Stage2) (LV.leaf i) (LV.leaf j) =
      card (K := QStar) four b15Stage2 *
        (b23xInnovation b15Stage2 q3 i * b23xOldMean b15Stage2 j +
          -(b23xOldMean b15Stage2 i * b23xInnovation b15Stage2 q3 j)) := by
  exact b23x_historical_general b15Stage2 b15Stage3 q3 q1
    b23x_stage23_subset b23x_stage23_birth rfl i j

theorem b23x_last_mean_agrees (i : Child four) :
    b23xOldMean b15Stage3 i = b23tOldLeafMean i := rfl

theorem b23x_last_innovation_agrees (i : Child four) :
    b23xInnovation b15Stage3 q4 i =
      b23tBirthInnovation (LV.leaf i) := rfl

end PLie
end LocalStar
