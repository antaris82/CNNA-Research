module

public import LocalStar.ResponseLorentzFormSpec

@[expose] public section

/-!
B1.2a: the response-derived Lorentz Gram operator J = Qfull - Pfull
is a symmetric DoubleZero operator infinitesimally invariant under all
actual singletonMixed generators from the kernel-checked B1.1 module.

This file does not assert the uniqueness direction of B1.2.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open Origin

/-- The raw Lorentz form lies in the existing four-dimensional DoubleZero carrier. -/
theorem b12RawForm_doubleZero : FullLie.DoubleZero b12RawForm := by
  unfold b12RawForm
  refine ⟨fun u => ?_, fun w => ?_⟩
  · show sumV four (fun v => Qfull u v + -Pfull u v) = 𝟘
    rw [sumV_sub, Qfull_doubleZero.1 u, pFull_pCarrier.1.1 u, add_neg_cancel]
  · show sumV four (fun u => Qfull u w + -Pfull u w) = 𝟘
    rw [sumV_sub, Qfull_doubleZero.2 w, pFull_pCarrier.1.2 w, add_neg_cancel]

/-! Projector action on the existing mixed blocks (no new response operator). -/

theorem b12_P_mul_mixPQ (i : Child four) :
    opMul Pfull (mixPQ i) = mixPQ i := by
  unfold mixPQ
  rw [← opMul_assoc Pfull Pfull (opMul (ri i) Qfull), pFull_idem]

theorem b12_Q_mul_mixPQ (i : Child four) :
    opMul Qfull (mixPQ i) = opZero := by
  unfold mixPQ
  rw [← opMul_assoc Qfull Pfull (opMul (ri i) Qfull), qP_zero,
    opMul_zero_left]

theorem b12_P_mul_mixQP (i : Child four) :
    opMul Pfull (mixQP i) = opZero := by
  unfold mixQP
  rw [← opMul_assoc Pfull Qfull (opMul (ri i) Pfull), pQ_zero,
    opMul_zero_left]

theorem b12_Q_mul_mixQP (i : Child four) :
    opMul Qfull (mixQP i) = mixQP i := by
  unfold mixQP
  rw [← opMul_assoc Qfull Qfull (opMul (ri i) Pfull), qFull_idem]

theorem b12_mixPQ_mul_P (i : Child four) :
    opMul (mixPQ i) Pfull = opZero := by
  unfold mixPQ
  rw [opMul_assoc Pfull (opMul (ri i) Qfull) Pfull,
    opMul_assoc (ri i) Qfull Pfull, qP_zero,
    opMul_zero_right, opMul_zero_right]

theorem b12_mixQP_mul_Q (i : Child four) :
    opMul (mixQP i) Qfull = opZero := by
  unfold mixQP
  rw [opMul_assoc Qfull (opMul (ri i) Pfull) Qfull,
    opMul_assoc (ri i) Pfull Qfull, pQ_zero,
    opMul_zero_right, opMul_zero_right]

theorem b12_mixPQ_mul_Q (i : Child four) :
    opMul (mixPQ i) Qfull = mixPQ i := by
  unfold mixPQ
  rw [opMul_assoc Pfull (opMul (ri i) Qfull) Qfull,
    opMul_assoc (ri i) Qfull Qfull, qFull_idem]

theorem b12_mixQP_mul_P (i : Child four) :
    opMul (mixQP i) Pfull = mixQP i := by
  unfold mixQP
  rw [opMul_assoc Qfull (opMul (ri i) Pfull) Pfull,
    opMul_assoc (ri i) Pfull Pfull, pFull_idem]

/-! Hence P and Q interchange the two off-diagonal blocks of each K_i. -/

theorem b12_P_mul_K (i : Child four) :
    opMul Pfull (singletonMixed i) = mixPQ i := by
  unfold singletonMixed
  funext u w
  rw [opMul_add_right, b12_P_mul_mixPQ, b12_P_mul_mixQP]
  exact add_zero _

theorem b12_Q_mul_K (i : Child four) :
    opMul Qfull (singletonMixed i) = mixQP i := by
  unfold singletonMixed
  funext u w
  rw [opMul_add_right, b12_Q_mul_mixPQ, b12_Q_mul_mixQP]
  exact zero_add _

theorem b12_K_mul_P (i : Child four) :
    opMul (singletonMixed i) Pfull = mixQP i := by
  unfold singletonMixed
  funext u w
  rw [opMul_add_left, b12_mixPQ_mul_P, b12_mixQP_mul_P]
  exact zero_add _

theorem b12_K_mul_Q (i : Child four) :
    opMul (singletonMixed i) Qfull = mixPQ i := by
  unfold singletonMixed
  funext u w
  rw [opMul_add_left, b12_mixPQ_mul_Q, b12_mixQP_mul_Q]
  exact add_zero _

/-- Scalar cancellation certificate for the anti-commutator. -/
theorem b12_pair_cancel (a b : QStar) :
    (a + -b) + (b + -a) = 𝟘 := by
  calc
    (a + -b) + (b + -a) = (a + b) + (-b + -a) :=
      add_add_add_comm a (-b) b (-a)
    _ = a + ((b + -b) + -a) := by
      rw [add_assoc a b (-b + -a), ← add_assoc b (-b) (-a)]
    _ = 𝟘 := by
      rw [add_neg_cancel, zero_add, add_neg_cancel]

/-- B1.2a: every existing singleton-mixed generator anti-commutes with J. -/
theorem b12RawForm_invariant : b12Invariant b12RawForm := by
  intro i
  funext u w
  change opMul (singletonMixed i) (opSub Qfull Pfull) u w +
    opMul (opSub Qfull Pfull) (singletonMixed i) u w = 𝟘
  rw [opMul_sub_right, opMul_sub_left,
    b12_K_mul_Q, b12_K_mul_P, b12_Q_mul_K, b12_P_mul_K]
  exact b12_pair_cancel _ _

/-- B1.2a: canonical existence (the missing nontrivial half of nonemptiness). -/
theorem b12RawForm_admissible : b12Admissible b12RawForm :=
  ⟨b12RawForm_doubleZero, b12RawForm_symm, b12RawForm_invariant⟩

/-- Scalar multiples remain invariant; this proves the reverse implication
of `b12Target`, but not the uniqueness/forward implication. -/
theorem b12Smul_admissible (c : QStar) :
    b12Admissible (opSmul c b12RawForm) := by
  refine ⟨FullLie.doubleZero_smul c b12RawForm_doubleZero, ?_, ?_⟩
  · intro u w
    change c * b12RawForm u w = c * b12RawForm w u
    rw [b12RawForm_symm u w]
  · intro i
    funext u w
    change opMul (singletonMixed i) (opSmul c b12RawForm) u w +
      opMul (opSmul c b12RawForm) (singletonMixed i) u w = 𝟘
    rw [opMul_smul_right, opMul_smul_left]
    have h := congrFun (congrFun (b12RawForm_invariant i) u) w
    change opMul (singletonMixed i) b12RawForm u w +
      opMul b12RawForm (singletonMixed i) u w = 𝟘 at h
    rw [← left_distrib, h, mul_zero]

/-- The `←` direction of B1.2, for all symmetric zero-sum Gram forms. -/
theorem b12Target_reverse (G : Op four)
    (h : ∃ c : QStar, G = opSmul c b12RawForm) : b12Admissible G := by
  obtain ⟨c, hc⟩ := h
  rw [hc]
  exact b12Smul_admissible c

end PLie
end LocalStar
