module

public import LocalStar.ResponseGenesisLongitudinalNormalization

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23ah_scalar_cert :
    polyCheck
      ((vv i0 * vv i1) * ((vv i1 * vv i2) * (vv i3 * vv i4)))
      (((vv i0 * vv i4) * (vv i2 * vv i3)) * (vv i1 * vv i1)) = true := by
  decide +kernel

theorem b23ah_birth_scalar (A B : Child four → Bool)
    (old : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙) :
    (inv (card (K := QStar) four B + 𝟙) *
        inv (card (K := QStar) four B)) *
      ((inv (card (K := QStar) four A + 𝟙) *
          inv (card (K := QStar) four A)) *
        pair (sigR B) (sigR A)) =
      inv (card (K := QStar) four B) *
        inv (card (K := QStar) four B) := by
  have hInv : inv (card (K := QStar) four A + 𝟙) =
      inv (card (K := QStar) four B) :=
    congrArg inv hCard.symm
  rw [hInv, pair_comm (sigR B) (sigR A),
    b23ag_pair_nested A B hAB]
  let k : QStar := card (K := QStar) four A
  let l : QStar := card (K := QStar) four B
  change (inv (l + 𝟙) * inv l) *
      ((inv l * inv k) * (k * (l + 𝟙))) = inv l * inv l
  have h := polyCheck_sound
    (lookup [inv (l + 𝟙), inv l, inv k, k, l + 𝟙]) b23ah_scalar_cert
  change (inv (l + 𝟙) * inv l) *
      ((inv l * inv k) * (k * (l + 𝟙))) =
    ((inv (l + 𝟙) * (l + 𝟙)) * (inv k * k)) *
      (inv l * inv l) at h
  have hl : l + 𝟙 ≠ 𝟘 := card_succ_ne_zero B
  have hk : k ≠ 𝟘 := card_ne_zero (K := QStar) (A := A) (i := old) hOld
  rw [inv_mul_self (K := QStar) hl,
    inv_mul_self (K := QStar) hk] at h
  simp only [one_mul] at h
  exact h

theorem b23ah_longitudinal_comm_entry (A B : Child four → Bool)
    (old : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙)
    (u v : LV four) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A) u v =
      (inv (card (K := QStar) four B) *
        inv (card (K := QStar) four B)) *
          wedge (sigR B) (sigR A) u v := by
  have hBOld : B old = true := hAB old hOld
  let sB : QStar := inv (card (K := QStar) four B + 𝟙) *
    inv (card (K := QStar) four B)
  let sA : QStar := inv (card (K := QStar) four A + 𝟙) *
    inv (card (K := QStar) four A)
  calc
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A) u v =
        comm (opSmul sB (outer (sigR B) (sigR B)))
          (opSmul sA (outer (sigR A) (sigR A))) u v := by
      rw [b23ag_Q_outer B old hBOld, b23ag_Q_outer A old hOld]
    _ = sB * (sA * comm (outer (sigR B) (sigR B))
          (outer (sigR A) (sigR A)) u v) := by
      rw [comm_smul_left, comm_smul_right]
    _ = (sB * (sA * pair (sigR B) (sigR A))) *
          wedge (sigR B) (sigR A) u v := by
      rw [b23af_outer_comm_wedge]
      change sB * (sA *
        (pair (sigR B) (sigR A) * wedge (sigR B) (sigR A) u v)) =
        (sB * (sA * pair (sigR B) (sigR A))) *
          wedge (sigR B) (sigR A) u v
      rw [← mul_assoc sA (pair (sigR B) (sigR A))
        (wedge (sigR B) (sigR A) u v),
        ← mul_assoc sB (sA * pair (sigR B) (sigR A))
        (wedge (sigR B) (sigR A) u v)]
    _ = (inv (card (K := QStar) four B) *
          inv (card (K := QStar) four B)) *
          wedge (sigR B) (sigR A) u v := by
      exact congrArg (fun x : QStar =>
        x * wedge (sigR B) (sigR A) u v)
        (b23ah_birth_scalar A B old hAB hOld hCard)

theorem b23ah_longitudinal_comm (A B : Child four → Bool)
    (old : Child four)
    (hAB : ∀ i, A i = true → B i = true)
    (hOld : A old = true)
    (hCard : card (K := QStar) four B = card (K := QStar) four A + 𝟙) :
    comm (b23aaStageQCandidate B) (b23aaStageQCandidate A) =
      opSmul (inv (card (K := QStar) four B) *
        inv (card (K := QStar) four B))
        (wedge (sigR B) (sigR A)) := by
  funext u
  funext v
  exact b23ah_longitudinal_comm_entry A B old hAB hOld hCard u v

theorem b23ah_longitudinal_stage12 :
    comm (b23aaStageQCandidate b15Stage2)
      (b23aaStageQCandidate b15Stage1) =
    opSmul (inv (card (K := QStar) four b15Stage2) *
      inv (card (K := QStar) four b15Stage2))
        (wedge (sigR b15Stage2) (sigR b15Stage1)) := by
  exact b23ah_longitudinal_comm _ _ q1
    b23x_stage12_subset rfl b23y_stage12_count

theorem b23ah_longitudinal_stage23 :
    comm (b23aaStageQCandidate b15Stage3)
      (b23aaStageQCandidate b15Stage2) =
    opSmul (inv (card (K := QStar) four b15Stage3) *
      inv (card (K := QStar) four b15Stage3))
        (wedge (sigR b15Stage3) (sigR b15Stage2)) := by
  exact b23ah_longitudinal_comm _ _ q1
    b23x_stage23_subset rfl b23y_stage23_count

theorem b23ah_longitudinal_stage34 :
    comm (b23aaStageQCandidate b15Stage4)
      (b23aaStageQCandidate b15Stage3) =
    opSmul (inv (card (K := QStar) four b15Stage4) *
      inv (card (K := QStar) four b15Stage4))
        (wedge (sigR b15Stage4) (sigR b15Stage3)) := by
  exact b23ah_longitudinal_comm _ _ q1
    b15_stage3_subset rfl b23v_card_successor

end PLie
end LocalStar
