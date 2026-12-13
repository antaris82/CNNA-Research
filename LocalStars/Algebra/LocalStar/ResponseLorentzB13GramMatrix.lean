module

public import LocalStar.ResponseLorentzB13TransverseGram

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b13xBasis (i : Child four) : LV four → QStar :=
  if i = q1 then b13c_longitudinal
  else if i = q2 then b13c_transverse_1
  else if i = q3 then b13c_transverse_2
  else b13c_transverse_3

def b13xDiagonal (i : Child four) : QStar :=
  if i = q1 then 𝟙 + a3Quarter else -𝟙

theorem b13x_basis_q1 : b13xBasis q1 = b13c_longitudinal := by
  rfl

theorem b13x_basis_q2 : b13xBasis q2 = b13c_transverse_1 := by
  rfl

theorem b13x_basis_q3 : b13xBasis q3 = b13c_transverse_2 := by
  rfl

theorem b13x_basis_q4 : b13xBasis q4 = b13c_transverse_3 := by
  rfl

theorem b13x_diagonal_q1 : b13xDiagonal q1 = 𝟙 + a3Quarter := by
  rfl

theorem b13x_diagonal_q2 : b13xDiagonal q2 = -𝟙 := by
  rfl

theorem b13x_diagonal_q3 : b13xDiagonal q3 = -𝟙 := by
  rfl

theorem b13x_diagonal_q4 : b13xDiagonal q4 = -𝟙 := by
  rfl

theorem b13x_full_gram (i j : Child four) :
    b13mGram (b13xBasis i) (b13xBasis j) =
      delta i (b13xDiagonal i) j := by
  rcases four_cases i with hi | hi | hi | hi
  · subst i
    rcases four_cases j with hj | hj | hj | hj
    · subst j
      simpa only [b13x_basis_q1, b13x_diagonal_q1, delta_self] using b13n_gram_longitudinal
    · subst j
      simpa only [b13x_basis_q1, b13x_basis_q2, delta_ne _ (fun e => q12 e.symm)] using b13k_gram_longitudinal_t1_zero
    · subst j
      simpa only [b13x_basis_q1, b13x_basis_q3, delta_ne _ (fun e => q13 e.symm)] using b13k_gram_longitudinal_t2_zero
    · subst j
      simpa only [b13x_basis_q1, b13x_basis_q4, delta_ne _ (fun e => q14 e.symm)] using b13k_gram_longitudinal_t3_zero
  · subst i
    rcases four_cases j with hj | hj | hj | hj
    · subst j
      simpa only [b13x_basis_q2, b13x_basis_q1, delta_ne _ q12] using b13k_gram_t1_longitudinal_zero
    · subst j
      simpa only [b13x_basis_q2, b13x_diagonal_q2, delta_self] using b13w_gram_11
    · subst j
      simpa only [b13x_basis_q2, b13x_basis_q3, delta_ne _ (fun e => q23 e.symm)] using b13w_gram_12
    · subst j
      simpa only [b13x_basis_q2, b13x_basis_q4, delta_ne _ (fun e => q24 e.symm)] using b13w_gram_13
  · subst i
    rcases four_cases j with hj | hj | hj | hj
    · subst j
      simpa only [b13x_basis_q3, b13x_basis_q1, delta_ne _ q13] using b13k_gram_t2_longitudinal_zero
    · subst j
      simpa only [b13x_basis_q3, b13x_basis_q2, delta_ne _ q23] using b13w_gram_21
    · subst j
      simpa only [b13x_basis_q3, b13x_diagonal_q3, delta_self] using b13w_gram_22
    · subst j
      simpa only [b13x_basis_q3, b13x_basis_q4, delta_ne _ (fun e => q34 e.symm)] using b13w_gram_23
  · subst i
    rcases four_cases j with hj | hj | hj | hj
    · subst j
      simpa only [b13x_basis_q4, b13x_basis_q1, delta_ne _ q14] using b13k_gram_t3_longitudinal_zero
    · subst j
      simpa only [b13x_basis_q4, b13x_basis_q2, delta_ne _ q24] using b13w_gram_31
    · subst j
      simpa only [b13x_basis_q4, b13x_basis_q3, delta_ne _ q34] using b13w_gram_32
    · subst j
      simpa only [b13x_basis_q4, b13x_diagonal_q4, delta_self] using b13w_gram_33

end PLie
end LocalStar
