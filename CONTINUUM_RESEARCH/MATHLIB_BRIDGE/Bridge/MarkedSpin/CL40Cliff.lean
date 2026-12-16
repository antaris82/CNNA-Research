import Kinematics.Task11CliffordIso
import Kinematics.Task11CliffordHodgeBridge
import Kinematics.Task11Spin
import Mathlib.Algebra.Quaternion
-- CL-40 (claim 581a8cba23634f82935da90498281d3c): accepted candidate CL40Cliff.lean, body verbatim; integrated as comparison module Bridge.MarkedSpin.CL40Cliff.
-- No import line was renamed; all other lines are unchanged.

noncomputable section

namespace CL40
open Task9 Task10
open CliffordAlgebra

def bi (i : Fin 3) : Cl3 := (-omega) * cle i

theorem bi_wedge0 : bi 0 = Task11.iota (wedge (bvec 1) (bvec 2)) := by
  rw [bi, neg_mul, Task11.omega_mul_cle0, Task11.iota_bvec_bvec (by decide : (1 : Fin 3) ≠ 2)]

theorem bi_wedge1 : bi 1 = -(Task11.iota (wedge (bvec 0) (bvec 2))) := by
  rw [bi, neg_mul, Task11.omega_mul_cle1, Task11.iota_bvec_bvec (by decide : (0 : Fin 3) ≠ 2)]

theorem bi_wedge2 : bi 2 = Task11.iota (wedge (bvec 0) (bvec 1)) := by
  rw [bi, neg_mul, Task11.omega_mul_cle2, Task11.iota_bvec_bvec (by decide : (0 : Fin 3) ≠ 1)]

theorem bi_hodge (i : Fin 3) :
    Task11.iota (hodgeStar (wedge sOne (bvec i))) = -bi i := by
  rw [Task11.iota_intertwines, Task11.iota_one_bvec, bi, mul_neg]

private theorem bi_product (i j : Fin 3) : bi i * bi j = -(cle i * cle j) := by
  simp only [bi, neg_mul, mul_neg, neg_neg]
  calc
    (omega * cle i) * (omega * cle j) = omega * (cle i * omega) * cle j := by
      noncomm_ring
    _ = -(cle i * cle j) := by
      rw [← omega_comm_cle i, ← mul_assoc omega omega, omega_sq, neg_mul, one_mul, neg_mul]

theorem bi_sq (i : Fin 3) : bi i * bi i = -1 := by rw [bi_product, cle_sq]
theorem bi_01 : bi 0 * bi 1 = bi 2 := by rw [bi_product, bi, neg_mul, Task11.omega_mul_cle2]
theorem bi_12 : bi 1 * bi 2 = bi 0 := by rw [bi_product, bi, neg_mul, Task11.omega_mul_cle0]
theorem bi_20 : bi 2 * bi 0 = bi 1 := by rw [bi_product, t20, bi, neg_mul, Task11.omega_mul_cle1]
theorem bi_10 : bi 1 * bi 0 = -bi 2 := by rw [bi_product, t10, bi, neg_mul, Task11.omega_mul_cle2]
theorem bi_21 : bi 2 * bi 1 = -bi 0 := by rw [bi_product, t21, bi, neg_mul, Task11.omega_mul_cle0]
theorem bi_02 : bi 0 * bi 2 = -bi 1 := by rw [bi_product, bi, neg_mul, Task11.omega_mul_cle1, neg_neg]

private theorem revCle (i : Fin 3) : reverse (Q := q3) (cle i) = cle i :=
  reverse_ι _

theorem reverse_bi (i : Fin 3) : reverse (Q := q3) (bi i) = -bi i := by
  simp only [bi, reverse.map_mul, map_neg, reverse_omega, revCle, mul_neg, neg_mul, neg_neg]
  exact (omega_comm_cle i).symm

theorem omega_bi (i : Fin 3) : omega * bi i = cle i := by
  rw [bi, ← mul_assoc, mul_neg, omega_sq, neg_neg, one_mul]

def liftQ (q : Quaternion ℝ) : Cl3 :=
  q.re • (1 : Cl3) + q.imI • bi 0 + q.imJ • bi 1 + q.imK • bi 2

theorem liftQ_mul (q r : Quaternion ℝ) : liftQ (q * r) = liftQ q * liftQ r := by
  simp only [liftQ, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, mul_one,
    bi_sq, bi_01, bi_12, bi_20, bi_10, bi_21, bi_02, smul_neg]
  module

theorem liftQ_star (q : Quaternion ℝ) : liftQ (star q) = reverse (Q := q3) (liftQ q) := by
  simp only [liftQ, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    map_add, reverse.map_one, map_smul, reverse_bi, smul_neg, neg_smul]

theorem liftQ_one : liftQ 1 = 1 := by
  simp only [liftQ, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    one_smul, zero_smul, add_zero]

theorem liftQ_neg (q : Quaternion ℝ) : liftQ (-q) = -liftQ q := by
  simp only [liftQ, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    neg_smul, neg_add_rev]
  abel

private theorem inv_cle (i : Fin 3) : involute (Q := q3) (cle i) = -cle i :=
  involute_ι _

private theorem inv_omega : involute (Q := q3) omega = -omega := by
  simp only [omega, map_mul, inv_cle, neg_mul, mul_neg, neg_neg]

theorem involute_liftQ (q : Quaternion ℝ) : involute (Q := q3) (liftQ q) = liftQ q := by
  simp only [liftQ, bi, map_add, map_one, map_smul, map_mul, map_neg, inv_omega, inv_cle,
    mul_neg, neg_mul, neg_neg]

theorem liftQ_spin_element (q : Quaternion ℝ) (h : q * star q = 1) (h' : star q * q = 1) :
    Task11.IsSpinElem (liftQ q) := by
  have hc : Task11.cconj (liftQ q) = liftQ (star q) := by
    rw [Task11.cconj, ← liftQ_star, involute_liftQ]
  constructor
  · rw [hc, ← liftQ_mul, h, liftQ_one]
  · rw [hc, ← liftQ_mul, h', liftQ_one]

theorem liftQ_spinToCl (q : Quaternion ℝ) :
    spinToCl (q.re, ![q.imI,q.imJ,q.imK]) =
      q.re • (1 : Cl3) + omega * (liftQ q - q.re • (1 : Cl3)) := by
  rw [spinToCl_apply, ι_eq_sum]
  change algebraMap ℝ Cl3 q.re + (q.imI • cle 0 + q.imJ • cle 1 + q.imK • cle 2) = _
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [liftQ, mul_sub, mul_add, Algebra.mul_smul_comm, mul_one, omega_bi]
  abel

theorem liftQ_twisted (q x : Quaternion ℝ)
    (hu : q * star q = 1) (hs : (q * x * star q).re = x.re) :
    Task11.spinAct (liftQ q) (x.re, ![x.imI,x.imJ,x.imK]) =
      spinToCl ((q * x * star q).re,
        ![(q * x * star q).imI,(q * x * star q).imJ,(q * x * star q).imK]) := by
  rw [Task11.spinAct, ← liftQ_star, liftQ_spinToCl, liftQ_spinToCl, hs, liftQ_mul, liftQ_mul]
  have hunit : liftQ q * liftQ (star q) = 1 := by rw [← liftQ_mul, hu, liftQ_one]
  have hc : liftQ q * (x.re • (1 : Cl3)) * liftQ (star q) = x.re • (1 : Cl3) := by
    rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, hunit]
  have key (z : Cl3) : liftQ q * (omega * z) * liftQ (star q) =
      omega * (liftQ q * z * liftQ (star q)) := by
    calc
      _ = ((liftQ q * omega) * z) * liftQ (star q) := by rw [mul_assoc (liftQ q) omega z]
      _ = _ := by rw [← omega_central (liftQ q)]; noncomm_ring
  have hsub : liftQ q * (liftQ x - x.re • (1 : Cl3)) * liftQ (star q) =
      liftQ q * liftQ x * liftQ (star q) - x.re • (1 : Cl3) := by
    rw [mul_sub, sub_mul, hc]
  rw [mul_add, add_mul, hc, key, hsub]

end CL40
