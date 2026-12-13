module

public import LocalStar.ResponseGenesisLongitudinalWedgeKernel

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23ag_Q_outer_entry (B : Child four → Bool)
    (n : Child four) (hBn : B n = true) (u v : LV four) :
    b23aaStageQCandidate B u v =
      (inv (card (K := QStar) four B + 𝟙) *
        inv (card (K := QStar) four B)) *
        (sigR B u * sigR B v) := by
  let k : QStar := card (K := QStar) four B
  have hk : k ≠ 𝟘 := card_ne_zero (K := QStar) (A := B) (i := n) hBn
  have hc : inv k * k = 𝟙 := inv_mul_self (K := QStar) hk
  change inv (k + 𝟙) * (respR B u v + -respP B u v) =
    (inv (k + 𝟙) * inv k) * (sigR B u * sigR B v)
  calc
    inv (k + 𝟙) * (respR B u v + -respP B u v) =
        inv (k + 𝟙) * (𝟙 * (respR B u v + -respP B u v)) := by
      rw [one_mul]
    _ = inv (k + 𝟙) * ((inv k * k) * (respR B u v + -respP B u v)) := by
      rw [hc]
    _ = inv (k + 𝟙) * (inv k * (k * (respR B u v + -respP B u v))) := by
      rw [mul_assoc (inv k) k (respR B u v + -respP B u v)]
    _ = inv (k + 𝟙) * (inv k * (sigR B u * sigR B v)) := by
      have hs : k * (respR B u v + -respP B u v) =
          sigR B u * sigR B v := by
        change card (K := QStar) four B *
          opSub (respR B) (respP B) u v = sigR B u * sigR B v
        exact (b23ac_sigma_outer B u v).symm
      exact congrArg (fun x : QStar =>
        inv (k + 𝟙) * (inv k * x)) hs
    _ = (inv (k + 𝟙) * inv k) * (sigR B u * sigR B v) := by
      rw [mul_assoc]

theorem b23ag_Q_outer (B : Child four → Bool)
    (n : Child four) (hBn : B n = true) :
    b23aaStageQCandidate B =
      opSmul
        (inv (card (K := QStar) four B + 𝟙) *
          inv (card (K := QStar) four B))
        (outer (sigR B) (sigR B)) := by
  funext u
  funext v
  exact b23ag_Q_outer_entry B n hBn u v

theorem b23ag_indicator_nested (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) (i : Child four) :
    ind (A i) * (ind (B i) + -(-card (K := QStar) four B)) =
      ind (A i) * (card (K := QStar) four B + 𝟙) := by
  cases ha : A i with
  | false =>
    rw [ind_false, zero_mul, zero_mul]
  | true =>
    rw [hAB i ha, ind_true, one_mul, one_mul, neg_neg]
    exact add_comm (𝟙 : QStar) (card (K := QStar) four B)

theorem b23ag_pair_nested (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true) :
    pair (sigR A) (sigR B) =
      card (K := QStar) four A *
        (card (K := QStar) four B + 𝟙) := by
  rw [pair_sigR A (sigR B)]
  change sumC four (fun i =>
      ind (A i) * (ind (B i) + -(-card (K := QStar) four B))) =
    card (K := QStar) four A * (card (K := QStar) four B + 𝟙)
  rw [sumC_congr (fun i => b23ag_indicator_nested A B hAB i),
    sumC_mul_right, ← card_eq_sum]

theorem b23ag_pair_birth (A B : Child four → Bool)
    (hAB : ∀ i, A i = true → B i = true)
    (hCard : card (K := QStar) four B =
      card (K := QStar) four A + 𝟙) :
    pair (sigR B) (sigR A) =
      card (K := QStar) four A *
        ((card (K := QStar) four A + 𝟙) + 𝟙) := by
  rw [pair_comm (sigR B) (sigR A),
    b23ag_pair_nested A B hAB, hCard]

end PLie
end LocalStar
