module

public import LocalStar.ResponseLorentzB13SpanReconstruction

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13t_unique_coeffs (c d : Child four → QStar)
    (heq : ∀ u : LV four, b13yCombine c u = b13yCombine d u) :
    ∀ j : Child four, c j = d j := by
  intro j
  have hg :
      b13mGram (b13yCombine c) (b13xBasis j) =
        b13mGram (b13yCombine d) (b13xBasis j) := by
    unfold b13mGram
    apply sumV_congr
    intro u
    rw [heq u]
  have hm : c j * b13xDiagonal j = d j * b13xDiagonal j := by
    calc
      c j * b13xDiagonal j =
          b13mGram (b13yCombine c) (b13xBasis j) :=
        (b13y_gram_combine c j).symm
      _ = b13mGram (b13yCombine d) (b13xBasis j) := hg
      _ = d j * b13xDiagonal j := b13y_gram_combine d j
  have hm' : b13xDiagonal j * c j = b13xDiagonal j * d j := by
    calc
      b13xDiagonal j * c j = c j * b13xDiagonal j := mul_comm _ _
      _ = d j * b13xDiagonal j := hm
      _ = b13xDiagonal j * d j := mul_comm _ _
  exact mul_left_cancel' (b13y_diagonal_ne_zero j) hm'

theorem b13t_coeff_after_combine (c : Child four → QStar) :
    ∀ j : Child four,
      b13hCoeff (b13yCombine c) j = c j := by
  apply b13t_unique_coeffs
  exact b13s_span_zeroSum (b13yCombine c) (b13h_combine_zeroSum c)

theorem b13t_gram_radical_zero (v : LV four → QStar)
    (hz : sumV four v = 𝟘)
    (horth : ∀ j : Child four, b13mGram v (b13xBasis j) = 𝟘) :
    ∀ u : LV four, v u = 𝟘 := by
  let c : Child four → QStar := b13hCoeff v
  have hrep : ∀ u : LV four, b13yCombine c u = v u :=
    b13s_span_zeroSum v hz
  have hc : ∀ j : Child four, c j = 𝟘 := by
    intro j
    have hg : b13mGram (b13yCombine c) (b13xBasis j) = 𝟘 := by
      calc
        b13mGram (b13yCombine c) (b13xBasis j) =
            b13mGram v (b13xBasis j) := by
          unfold b13mGram
          apply sumV_congr
          intro u
          rw [hrep u]
        _ = 𝟘 := horth j
    have hp : c j * b13xDiagonal j = 𝟘 :=
      (b13y_gram_combine c j).symm.trans hg
    exact eq_zero_of_mul_eq_zero_left (b13y_diagonal_ne_zero j)
      ((mul_comm (b13xDiagonal j) (c j)).trans hp)
  intro u
  have hzcomb : b13yCombine c u = 𝟘 := by
    change sumC four (fun i => c i * b13xBasis i u) = 𝟘
    exact sumC_eq_zero (fun i => by rw [hc i, zero_mul])
  exact (hrep u).symm.trans hzcomb

theorem b13t_gram_nondegenerate (v : LV four → QStar)
    (hz : sumV four v = 𝟘)
    (horth : ∀ w : LV four → QStar,
      sumV four w = 𝟘 → b13mGram v w = 𝟘) :
    ∀ u : LV four, v u = 𝟘 := by
  apply b13t_gram_radical_zero v hz
  intro j
  exact horth (b13xBasis j) (b13h_basis_zeroSum j)

end PLie
end LocalStar
