module

public import LocalStar.ResponseLorentzB13GramMatrix

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b13yCombine (c : Child four → QStar) : LV four → QStar :=
  fun u => sumC four (fun i => c i * b13xBasis i u)

theorem b13y_diagonal_ne_zero (i : Child four) : b13xDiagonal i ≠ 𝟘 := by
  have hq : (𝟘 : QStar) < a3Quarter := by
    unfold a3Quarter
    rw [card_all]
    exact inv_pos (natCast_pos (TreeN.zero_lt_succ three))
  have hp : (𝟙 + a3Quarter : QStar) ≠ 𝟘 :=
    ne_zero_of_pos (lt_trans zero_lt_one (lt_add_of_pos_right hq))
  have hn : (-𝟙 : QStar) ≠ 𝟘 := by
    intro e
    apply one_ne_zero' (K := QStar)
    have he := congrArg (fun x : QStar => -x) e
    simpa only [neg_neg, neg_zero] using he
  rcases four_cases i with hi | hi | hi | hi
  · subst i
    rw [b13x_diagonal_q1]
    exact hp
  · subst i
    rw [b13x_diagonal_q2]
    exact hn
  · subst i
    rw [b13x_diagonal_q3]
    exact hn
  · subst i
    rw [b13x_diagonal_q4]
    exact hn

theorem b13y_delta_scale (c : Child four → QStar) (i j : Child four) :
    c i * delta i (b13xDiagonal i) j =
      delta j 𝟙 i * (c i * b13xDiagonal i) := by
  cases Child.decEq i j with
  | isTrue e =>
      subst i
      simp only [delta_self, one_mul]
  | isFalse h =>
      rw [delta_ne _ (fun e => h e.symm), delta_ne _ h, mul_zero, zero_mul]

theorem b13y_gram_combine (c : Child four → QStar) (j : Child four) :
    b13mGram (b13yCombine c) (b13xBasis j) =
      c j * b13xDiagonal j := by
  unfold b13mGram b13yCombine
  calc
    sumV four (fun u =>
        sumC four (fun i => c i * b13xBasis i u) *
          act b12RawForm (b13xBasis j) u) =
      sumV four (fun u => sumC four (fun i =>
        (c i * b13xBasis i u) * act b12RawForm (b13xBasis j) u)) := by
        apply sumV_congr
        intro u
        exact (sumC_mul_right four
          (act b12RawForm (b13xBasis j) u)
          (fun i => c i * b13xBasis i u)).symm
    _ = sumC four (fun i => sumV four (fun u =>
        (c i * b13xBasis i u) * act b12RawForm (b13xBasis j) u)) :=
        (sumC_sumV_swap (fun i u =>
          (c i * b13xBasis i u) * act b12RawForm (b13xBasis j) u)).symm
    _ = sumC four (fun i => c i *
        b13mGram (b13xBasis i) (b13xBasis j)) := by
        apply sumC_congr
        intro i
        change sumV four (fun u =>
          (c i * b13xBasis i u) * act b12RawForm (b13xBasis j) u) =
          c i * sumV four (fun u =>
            b13xBasis i u * act b12RawForm (b13xBasis j) u)
        calc
          _ = sumV four (fun u =>
              c i * (b13xBasis i u * act b12RawForm (b13xBasis j) u)) :=
                sumV_congr (fun u => mul_assoc _ _ _)
          _ = _ := sumV_mul_left _ _
    _ = sumC four (fun i => c i * delta i (b13xDiagonal i) j) := by
        apply sumC_congr
        intro i
        rw [b13x_full_gram]
    _ = sumC four (fun i => delta j 𝟙 i * (c i * b13xDiagonal i)) :=
        sumC_congr (fun i => b13y_delta_scale c i j)
    _ = c j * b13xDiagonal j := sumC_delta_mul j _

theorem b13y_linear_independent (c : Child four → QStar)
    (hzero : ∀ u : LV four, b13yCombine c u = 𝟘) :
    ∀ j : Child four, c j = 𝟘 := by
  intro j
  have hz : b13mGram (b13yCombine c) (b13xBasis j) = 𝟘 := by
    unfold b13mGram
    apply sumV_eq_zero
    intro u
    rw [hzero u, zero_mul]
  have hc : c j * b13xDiagonal j = 𝟘 :=
    (b13y_gram_combine c j).symm.trans hz
  exact eq_zero_of_mul_eq_zero_left (b13y_diagonal_ne_zero j)
    ((mul_comm (b13xDiagonal j) (c j)).trans hc)

end PLie
end LocalStar
