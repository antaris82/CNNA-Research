import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R243_CONCRETE_MODES.R243_ConcreteModes

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

/-! # R243C – Nichtkommutativität aus einer Winkeleigenmode

Ist `U ≠ 0` eine Winkeleigenmode `P_a P_d P_a U = λ U`, `P_a U = U`, mit rationalem `λ ∉ {0,1}`,
so verschwindet der Kommutator `[P_a,P_d] U` nicht.
Beweis: Aus `P_a P_d U = P_d P_a U = P_d U` folgt `P_d U = λU`; Idempotenz von `P_d` liefert
`λ²U = λU`, also `λ(1−λ)U = 0` und damit `U = 0`.

Angewandt auf die beiden R243-Moden: beide Sektorpaare sind auf ihrer Mode nichtkommutativ.
Für das senäre Paar steht dies neben der exakten Ordnung drei auf der Winkelebene:
Nichtkommutativität erzwingt keine Nichtperiodizität. -/

theorem r243C_cert_factor : polyCheck ((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero))
    ((PE.var TreeN.zero)+(-((PE.var TreeN.zero)*(PE.var TreeN.zero)))) = true := by decide +kernel
theorem r243C_alg_factor (l : QStar) : (𝟙+(-l))*l = l+(-(l*l)) :=
  polyCheck_sound (ρ := lookup [l]) r243C_cert_factor

/-- Allgemeines Kriterium: eine Winkeleigenmode mit `λ(1−λ) ≠ 0` erzwingt einen nichtverschwindenden Kommutator. -/
theorem r243C_angleMode_noncommute (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : QStar)
    (U : R174Vector p) (h : OmegaHaarAngleMode p a d (TreeR.ofQ l) U)
    (hl : (𝟙+(-l))*l ≠ 𝟘) (hne : U ≠ omegaHaarCompletion_zero p) :
    omegaHaarCompletion_commutator p a d U ≠ omegaHaarCompletion_zero p := by
  intro hc
  have hcom := (omegaHaarCompletion_difference_zero_iff p _ _).mp hc
  have hU := h.1
  rw [hU] at hcom
  have hang : omegaHaarCompletion_reminimize p d U = omegaHaarCompletion_scale p (TreeR.ofQ l) U := by
    have h2 := h.2
    unfold omegaHaarAngle at h2
    rw [hU,hcom] at h2
    exact h2
  have hidem := omegaHaarCompletion_reminimize_idem p d U
  rw [hang,omegaHaarCompletion_reminimize_scale,hang,omegaHaarCompletion_scale_mul] at hidem
  have hz : omegaHaarCompletion_scale p (TreeR.ofQ ((𝟙+(-l))*l)) U = omegaHaarCompletion_zero p := by
    rw [r243C_alg_factor,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul,omegaHaarCompletion_scale_add_scalar,← hidem,
      ← omegaHaarCompletion_scale_add_scalar,add_neg_cancel,omegaHaarCompletion_scale_zero]
  have hinv : TreeR.ofQ (inv ((𝟙+(-l))*l))*TreeR.ofQ ((𝟙+(-l))*l) = (𝟙 : TreeR QStar) :=
    (TreeR.ofQ_mul _ _).symm.trans ((congrArg TreeR.ofQ (inv_mul_cancel' hl)).trans TreeR.ofQ_one)
  apply hne
  calc U = omegaHaarCompletion_scale p 𝟙 U := (omegaHaarCompletion_scale_one p U).symm
    _ = omegaHaarCompletion_scale p (TreeR.ofQ (inv ((𝟙+(-l))*l))*TreeR.ofQ ((𝟙+(-l))*l)) U := by rw [hinv]
    _ = omegaHaarCompletion_scale p (TreeR.ofQ (inv ((𝟙+(-l))*l)))
          (omegaHaarCompletion_scale p (TreeR.ofQ ((𝟙+(-l))*l)) U) := (omegaHaarCompletion_scale_mul p U _ _).symm
    _ = omegaHaarCompletion_zero p := by rw [hz,omegaHaarCompletion_scale_zeroVector]

local instance r243CQDecEq : DecidableEq QStar := fun x y => decEqK x y

private theorem r243C_q4_factor_ne : (𝟙+(-r240LambdaQ4))*r240LambdaQ4 ≠ 𝟘 := by
  have hp : (𝟘 : QStar) < (𝟙 + -r240LambdaQ4)*r240LambdaQ4 := by decide +kernel
  exact LocalStar.ne_zero_of_pos hp

private theorem r243C_q6_factor_ne : (𝟙+(-r240LambdaQ6))*r240LambdaQ6 ≠ 𝟘 := by
  have hp : (𝟘 : QStar) < (𝟙 + -r240LambdaQ6)*r240LambdaQ6 := by decide +kernel
  exact LocalStar.ne_zero_of_pos hp

/-- Binär–quaternär: der Kommutator ist auf `W` nicht null. -/
theorem r243C_q4_noncommute (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (r240QuaternaryIndex o) (r229Witness o) ≠
      omegaHaarCompletion_zero o :=
  r243C_angleMode_noncommute o _ _ r240LambdaQ4 (r229Witness o) (r243_q4_angleMode o) r243C_q4_factor_ne (r96E_P55 o).2

/-- Binär–senär: der Kommutator ist auf `η` nicht null. -/
theorem r243C_q6_noncommute (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o) ≠
      omegaHaarCompletion_zero o :=
  r243C_angleMode_noncommute o _ _ r240LambdaQ6 (r240DepthTwoWitness o) (r243_q6_angleMode o) r243C_q6_factor_ne
    (r240_depth_two_nonzero o)

/-- Gegenbeispiel in einem Satz: nichtkommutatives Sektorpaar mit exakter Ordnung drei auf der Winkelebene. -/
theorem r243C_senary_noncommutative_and_order_three (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o) ≠
      omegaHaarCompletion_zero o ∧
    (∀ x y : TreeR QStar, r243SenaryIter o (TreeN.succ (TreeN.succ TreeN.one)) (r243SenaryPlane o x y) = r243SenaryPlane o x y) ∧
    ¬ (∀ x y : TreeR QStar, r243SenaryIter o TreeN.one (r243SenaryPlane o x y) = r243SenaryPlane o x y) ∧
    ¬ (∀ x y : TreeR QStar, r243SenaryIter o (TreeN.succ TreeN.one) (r243SenaryPlane o x y) = r243SenaryPlane o x y) :=
  ⟨r243C_q6_noncommute o,r243_senary_three_steps o,r243_senary_not_one o,r243_senary_not_two o⟩

end LocalStar.Rootless
