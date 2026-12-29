import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import HaarSieveProduct

open CSR CRing TField TOField

namespace LocalStar.Rootless.HaarSieve

set_option warningAsError true

theorem one_step_energy (b d : TreeN) :
    r248CEnergy b d =
      (sieveFactor (TreeN.succ b) * sieveFactor (TreeN.succ b)) *
        (inv (r249M b) + -inv (r249M d)) := by
  have hq : r249P b ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  have hu : r249M b ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) b
  have hv : r249M d ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) d
  have hs : sieveFactor (TreeN.succ b) = r249M b * inv (r249P b) := by
    change 𝟙 + -inv (r249P b) = _
    rw [← r249_p_minus_one, right_distrib, mul_inv_cancel' hq, neg_mul, one_mul]
  have hd : r249P d + -r249P b = r249M d + -r249M b := by
    change (𝟙 + r249M d) + -(𝟙 + r249M b) = _
    rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add]
  have he : r249M b * (inv (r249M b) + -inv (r249M d)) =
      (r249M d + -r249M b) * inv (r249M d) := by
    rw [left_distrib, mul_inv_cancel' hu, mul_neg, right_distrib, mul_inv_cancel' hv, neg_mul]
  change (inv (r249P b) * inv (r249P b)) *
    (r249M b * ((r249P d + -r249P b) * inv (r249M d))) = _
  rw [hs, hd, ← he, mul_mul_mul_comm (r249M b) (inv (r249P b)),
    mul_comm (r249M b * r249M b) (inv (r249P b) * inv (r249P b)),
    mul_assoc (inv (r249P b) * inv (r249P b)), mul_assoc (r249M b)]

theorem path_angle_trace (b d k : TreeN) :
    ((r249P b + 𝟙) * (r249P d + -𝟙)) * r249Lambda b d k =
      (r249P d + -r249P b) *
        (sieveFactor (TreeN.succ b) * normalizedTrace (k+k) (TreeN.succ b)) := by
  rw [r249C_lambda_closed,
    sieveFactor_mul_normalizedTrace _ _ (TreeN.zero_lt_succ b),
    omegaSectorCylinderWeight_decay, r248_decay_add]

def angleRatio (b d k : TreeN) : QStar :=
  inv (r249P d + -r249P b) * (((r249P b + 𝟙) * (r249P d + -𝟙)) * r249Lambda b d k)

theorem angleRatio_eq (b d k : TreeN) (hlt : TreeN.PathLT b d) :
    angleRatio b d k = sieveFactor (TreeN.succ b) * normalizedTrace (k+k) (TreeN.succ b) := by
  have h : r249P d + -r249P b ≠ 𝟘 := fun h => ne_of_lt (r249C_QmP_pos b d hlt) h.symm
  unfold angleRatio
  rw [path_angle_trace, ← mul_assoc, TField.inv_mul_cancel' h, one_mul]

def angleProduct (select : TreeN → Bool) (wider : TreeN → TreeN) (k cutoff : TreeN) : QStar :=
  selectedProduct select
    (fun m => angleRatio (TreeN.pred m) (wider (TreeN.pred m)) k) cutoff

theorem angleProduct_eq (select : TreeN → Bool) (wider : TreeN → TreeN)
    (hw : ∀ b, TreeN.PathLT b (wider b)) (k cutoff : TreeN) :
    angleProduct select wider k cutoff =
      sieveProduct select cutoff * traceProduct select (k+k) cutoff := by
  unfold angleProduct sieveProduct traceProduct
  induction cutoff with
  | nil => change (𝟙 : QStar) = 𝟙 * 𝟙
           exact (one_mul _).symm
  | cons c b ih =>
      by_cases hs : select (TreeN.succ (TreeN.succ b)) = true
      · simp only [selectedProduct, hs, ite_true]
        rw [ih, mul_mul_mul_comm]
        exact congrArg (fun a => _ * a) (angleRatio_eq b (wider b) k (hw b))
      · simp only [selectedProduct, hs]
        exact ih

theorem angleProduct_bound (select : TreeN → Bool) (wider : TreeN → TreeN)
    (hw : ∀ b, TreeN.PathLT b (wider b)) (k cutoff : TreeN) :
    let e := 𝟙 + -angleProduct select wider (TreeN.succ k) cutoff
    𝟘 ≤ e ∧ e ≤ eps (k+k) * (𝟙 + -inv (natCast (TreeN.succ cutoff))) := by
  dsimp only
  rw [angleProduct_eq _ _ hw]
  have hn : TreeN.succ k + TreeN.succ k = TreeN.succ (TreeN.succ (k+k)) := by
    change TreeN.succ (k + TreeN.succ k) = _
    rw [TreeN.add_succ]
  rw [hn]
  exact traceProduct_relative_error_with_cutoff select (k+k) cutoff

#print axioms one_step_energy
#print axioms path_angle_trace
#print axioms angleRatio_eq
#print axioms angleProduct_eq
#print axioms angleProduct_bound

end LocalStar.Rootless.HaarSieve
