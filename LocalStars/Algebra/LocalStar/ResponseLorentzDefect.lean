module

public import LocalStar.ResponsePLieClassification

@[expose] public section

/-!
B1.1: The commutator of the canonical mixed singleton response operators
is exactly the established A3 full-to-P commutator defect.

Proof outline: Q sends all singleton incidence vectors to the same vector.
Consequently the longitudinal cross product is symmetric in the two
singleton indices, and the remaining commutator is precisely the A3 defect.

This module uses only the existing intrinsic QStar arithmetic and operators.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn Origin

def ri (i : Child four) : Op four := respR (single i)

/-- Symmetry of the pre-existing complement `Qfull`. -/
theorem qFull_symm : IsSymm Qfull := by
  intro u w
  change (dV w u + -FullLie.sInv four) + -Pfull u w =
    (dV u w + -FullLie.sInv four) + -Pfull w u
  rw [dV_symm w u, pFull_symm u w]

/-- Small symbolic certificate for the preceding center value. -/
theorem qInc_center_cert :
    polyCheck ((-vv i0) + -(PE.one + -vv i0)) (-PE.one) = true := by
  decide +kernel

/-- The Q-projected incidence vector at the center equals `-1`. -/
theorem qInc_center (i : Child four) :
    act Qfull (incVec i) LV.center = -𝟙 := by
  rw [a3_act_incVec, a3_qfull_center_leaf, a3_qfull_center_center]
  exact polyCheck_sound (lookup [FullLie.sInv four]) qInc_center_cert

/-- Small symbolic certificate for the leaf value of Q-projected incidence. -/
theorem qInc_leaf_cert :
    polyCheck (((vv i0 + -vv i1) + -(vv i0 + -vv i2)) + -(-vv i1))
      (vv i2) = true := by
  decide +kernel

/-- The Q-projected incidence vector at every leaf is uniformly `1/4`. -/
theorem qInc_leaf (i k : Child four) :
    act Qfull (incVec i) (LV.leaf k) =
      inv (card (K := QStar) four (fun _ => true)) := by
  rw [a3_act_incVec, a3_qfull_leaf_leaf, a3_qfull_leaf_center]
  exact polyCheck_sound
    (lookup [delta i 𝟙 k, FullLie.sInv four,
      inv (card (K := QStar) four (fun _ => true))])
    qInc_leaf_cert

/-- All root-retained singleton incidence vectors have identical Q-projection. -/
theorem qInc_eq (i j : Child four) :
    act Qfull (incVec i) = act Qfull (incVec j) := by
  funext u
  cases u with
  | center => exact (qInc_center i).trans (qInc_center j).symm
  | leaf k => exact (qInc_leaf i k).trans (qInc_leaf j k).symm

/-- The P-contraction can be reduced to the known transverse leaf entry. -/
theorem pInc_pair_value (i j : Child four) :
    sumV four (fun x => incVec i x * act Pfull (incVec j) x) =
      delta j 𝟙 i + -inv (card (K := QStar) four (fun _ => true)) := by
  change sumV four (fun x =>
      (dV (LV.leaf i) x + -dV LV.center x) * a3ProjectedInc j x) = _
  rw [sumV_congr (fun x => by rw [right_distrib, neg_mul]), sumV_sub]
  rw [sumV_dV, sumV_dV, a3_projectedInc_leaf,
    a3_projectedInc_center, neg_zero, add_zero]

/-- Symmetry of the intrinsic P-contraction for singleton incidence vectors. -/
theorem pInc_pair_symm (i j : Child four) :
    sumV four (fun x => incVec i x * act Pfull (incVec j) x) =
    sumV four (fun x => incVec j x * act Pfull (incVec i) x) := by
  calc
    sumV four (fun x => incVec i x * act Pfull (incVec j) x) =
        delta j 𝟙 i + -inv (card (K := QStar) four (fun _ => true)) :=
      pInc_pair_value i j
    _ = delta i 𝟙 j + -inv (card (K := QStar) four (fun _ => true)) := by
      rw [delta_comm]
    _ = sumV four (fun x => incVec j x * act Pfull (incVec i) x) :=
      (pInc_pair_value j i).symm

/-- Longitudinal cross block, kept in exactly the parenthesis shape needed
for the outer-product factorization. -/
def longCross (i j : Child four) : Op four :=
  opMul Qfull (opMul (ri i) (opMul Pfull (opMul (ri j) Qfull)))

/-- Factorization of the longitudinal cross term: only existing outer-products. -/
theorem longCross_factor (i j : Child four) :
    longCross i j =
      opSmul (sumV four (fun x => incVec i x * act Pfull (incVec j) x))
        (outer (act Qfull (incVec i)) (act Qfull (incVec j))) := by
  unfold longCross ri
  rw [FullLie.respR_single i, FullLie.respR_single j]
  change opMul Qfull (opMul (outer (incVec i) (incVec i))
    (opMul Pfull (opMul (outer (incVec j) (incVec j)) Qfull))) = _
  rw [a3_mul_outer_right_symm Qfull qFull_symm (incVec j) (incVec j)]
  rw [a3_mul_outer_left Pfull (incVec j) (act Qfull (incVec j))]
  rw [a3_mul_outer_outer (incVec i) (incVec i)
    (act Pfull (incVec j)) (act Qfull (incVec j))]
  rw [a3_mul_outer_left_smul Qfull
    (sumV four (fun x => incVec i x * act Pfull (incVec j) x))
    (incVec i) (act Qfull (incVec j))]

/-- B1.1a: the potentially obstructing longitudinal commutator vanishes. -/
theorem longCross_symm (i j : Child four) : longCross i j = longCross j i := by
  calc
    longCross i j =
        opSmul (sumV four (fun x => incVec i x * act Pfull (incVec j) x))
          (outer (act Qfull (incVec i)) (act Qfull (incVec j))) := longCross_factor i j
    _ = opSmul (sumV four (fun x => incVec j x * act Pfull (incVec i) x))
          (outer (act Qfull (incVec j)) (act Qfull (incVec i))) := by
          rw [pInc_pair_symm i j, qInc_eq i j]
    _ = longCross j i := (longCross_factor j i).symm

/-- Existing left and right mixed blocks of each actual singleton response. -/
def mixPQ (i : Child four) : Op four :=
  opMul Pfull (opMul (ri i) Qfull)

def mixQP (i : Child four) : Op four :=
  opMul Qfull (opMul (ri i) Pfull)

/-- The canonical mixed operator contains NO independent Lorentz generator. -/
def singletonMixed (i : Child four) : Op four :=
  opAdd (mixPQ i) (mixQP i)

theorem opMul_zero_left (X : Op four) : opMul opZero X = opZero := by
  funext u w
  exact sumV_eq_zero (fun _ => zero_mul _)

theorem opMul_zero_right (X : Op four) : opMul X opZero = opZero := by
  funext u w
  exact sumV_eq_zero (fun _ => mul_zero _)

/-- The transverse and longitudinal full-carrier projectors are orthogonal. -/
theorem pQ_zero : opMul Pfull Qfull = opZero := by
  calc
    opMul Pfull Qfull =
        opSub (opMul Pfull (FullLie.uDZ four)) (opMul Pfull Pfull) := by
          funext u w
          exact opMul_sub_right (FullLie.uDZ four) Pfull Pfull u w
    _ = opSub Pfull Pfull := by
          rw [FullLie.mul_uDZ pFull_pCarrier.1, pFull_idem]
    _ = opZero := by
          funext u w
          exact add_neg_cancel _

theorem qP_zero : opMul Qfull Pfull = opZero := by
  calc
    opMul Qfull Pfull =
        opSub (opMul (FullLie.uDZ four) Pfull) (opMul Pfull Pfull) := by
          funext u w
          exact opMul_sub_left (FullLie.uDZ four) Pfull Pfull u w
    _ = opSub Pfull Pfull := by
          rw [FullLie.uDZ_mul pFull_pCarrier.1, pFull_idem]
    _ = opZero := by
          funext u w
          exact add_neg_cancel _

/-- The complement is idempotent on the ambient labelled carrier. -/
theorem qFull_idem : opMul Qfull Qfull = Qfull := by
  have h : opAdd (opMul Qfull Pfull) (opMul Qfull Qfull) = Qfull := by
    calc
      opAdd (opMul Qfull Pfull) (opMul Qfull Qfull) =
          opMul Qfull (opAdd Pfull Qfull) := by
            funext u w
            exact (opMul_add_right Pfull Qfull Qfull u w).symm
      _ = opMul Qfull (FullLie.uDZ four) := by rw [fullUnit_split]
      _ = Qfull := FullLie.mul_uDZ Qfull_doubleZero
  rw [qP_zero] at h
  funext u w
  have hw := congrFun (congrFun h u) w
  exact (zero_add _).symm.trans hw

/-- Products of the P-to-Q blocks vanish because Q P = 0. -/
theorem mixPQ_mul_mixPQ_zero (i j : Child four) :
    opMul (mixPQ i) (mixPQ j) = opZero := by
  unfold mixPQ
  rw [opMul_assoc Pfull (opMul (ri i) Qfull)
      (opMul Pfull (opMul (ri j) Qfull))]
  rw [opMul_assoc (ri i) Qfull (opMul Pfull (opMul (ri j) Qfull))]
  rw [← opMul_assoc Qfull Pfull (opMul (ri j) Qfull)]
  rw [qP_zero, opMul_zero_left, opMul_zero_right, opMul_zero_right]

/-- Products of the Q-to-P blocks vanish because P Q = 0. -/
theorem mixQP_mul_mixQP_zero (i j : Child four) :
    opMul (mixQP i) (mixQP j) = opZero := by
  unfold mixQP
  rw [opMul_assoc Qfull (opMul (ri i) Pfull)
      (opMul Qfull (opMul (ri j) Pfull))]
  rw [opMul_assoc (ri i) Pfull (opMul Qfull (opMul (ri j) Pfull))]
  rw [← opMul_assoc Pfull Qfull (opMul (ri j) Pfull)]
  rw [pQ_zero, opMul_zero_left, opMul_zero_right, opMul_zero_right]

/-- The P-Q followed by Q-P product is exactly the existing A3 mixed block. -/
theorem mixPQ_mul_mixQP (i j : Child four) :
    opMul (mixPQ i) (mixQP j) = mixedPqP (ri i) (ri j) := by
  unfold mixPQ mixQP
  rw [opMul_assoc Pfull (opMul (ri i) Qfull)
      (opMul Qfull (opMul (ri j) Pfull))]
  rw [opMul_assoc (ri i) Qfull (opMul Qfull (opMul (ri j) Pfull))]
  rw [← opMul_assoc Qfull Qfull (opMul (ri j) Pfull)]
  rw [qFull_idem]
  rfl

/-- The reverse block product is the longitudinal cross term. -/
theorem mixQP_mul_mixPQ (i j : Child four) :
    opMul (mixQP i) (mixPQ j) = longCross i j := by
  unfold mixQP mixPQ
  rw [opMul_assoc Qfull (opMul (ri i) Pfull)
      (opMul Pfull (opMul (ri j) Qfull))]
  rw [opMul_assoc (ri i) Pfull (opMul Pfull (opMul (ri j) Qfull))]
  rw [← opMul_assoc Pfull Pfull (opMul (ri j) Qfull)]
  rw [pFull_idem]
  rfl

/-- All mixed singleton products have precisely two surviving blocks. -/
theorem singletonMixed_product (i j : Child four) :
    opMul (singletonMixed i) (singletonMixed j) =
      opAdd (mixedPqP (ri i) (ri j)) (longCross i j) := by
  unfold singletonMixed
  funext u w
  rw [opMul_add_left, opMul_add_right, opMul_add_right]
  rw [mixPQ_mul_mixPQ_zero, mixPQ_mul_mixQP,
      mixQP_mul_mixPQ, mixQP_mul_mixQP_zero]
  change (𝟘 + mixedPqP (ri i) (ri j) u w) +
    (longCross i j u w + 𝟘) =
    mixedPqP (ri i) (ri j) u w + longCross i j u w
  rw [zero_add, add_zero]

/-- A three-variable ring-polynomial identity avoids any large matrix reduction. -/
theorem b11_cancel_cert :
    polyCheck ((vv i0 + vv i1) + -(vv i2 + vv i1))
      (vv i0 + -vv i2) = true := by
  decide +kernel

/-- B1.1: the existing A3 defect is exactly the commutator of the
canonical longitudinal-transverse mixed singleton response operators. -/
theorem singletonMixed_comm_eq_defect (i j : Child four) :
    comm (singletonMixed i) (singletonMixed j) =
      fullPDefect (respR (single i)) (respR (single j)) := by
  funext u w
  change opMul (singletonMixed i) (singletonMixed j) u w +
      -opMul (singletonMixed j) (singletonMixed i) u w =
    mixedPqP (ri i) (ri j) u w + -mixedPqP (ri j) (ri i) u w
  rw [singletonMixed_product i j, singletonMixed_product j i,
    longCross_symm i j]
  exact polyCheck_sound
    (lookup [mixedPqP (ri i) (ri j) u w,
      longCross j i u w,
      mixedPqP (ri j) (ri i) u w])
    b11_cancel_cert

/-- Nonzero witness inherited directly from the existing A3 proof. -/
theorem singletonMixed_comm_q12_ne_zero :
    comm (singletonMixed q1) (singletonMixed q2) ≠ opZero := by
  rw [singletonMixed_comm_eq_defect]
  exact a3_singleton_defect_ne_zero

end PLie
end LocalStar
