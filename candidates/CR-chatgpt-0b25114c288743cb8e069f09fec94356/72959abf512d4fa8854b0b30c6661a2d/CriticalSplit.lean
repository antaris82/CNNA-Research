import Rootless_Global.G308CylinderRefinement
import Phase3_0221.CL188WordPartition

open CSR CRing TField TOField LocalStar LocalStar.Rootless ListOps PolyId

namespace CNNA.CriticalSplit

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
variable (b : TreeN)

def rho : QStar := inv (omegaNoteArity b)

theorem critical : gWordRatio b (rho b) = 𝟙 :=
    LocalStar.mul_inv_self (LocalStar.ne_zero_of_pos (omegaNoteArity_positive b))

theorem positive : 𝟘 < rho b := inv_pos (omegaNoteArity_positive b)

theorem divides (x : QStar) : natCast (s b) * (rho b * x) = x := by
    rw [← mul_assoc, show natCast (s b) * rho b = 𝟙 from critical b, one_mul]

def cost (f : Child (s b) → QStar) := FinSum.sumC (s b) (fun i => f i * f i)

theorem flat_cost (x : QStar) :
    cost b (fun _ => rho b * x) = rho b * (x * x) := by
    unfold cost
    rw [sumC_const, ← mul_assoc, divides, mul_left_comm]

theorem split (x : QStar) (f : Child (s b) → QStar) (hf : FinSum.sumC (s b) f = x) :
    cost b f = rho b * (x * x) + cost b (fun i => f i + -(rho b * x)) := by
    let m := rho b * x
    let d := fun i => f i + -m
    have hd : FinSum.sumC (s b) d = 𝟘 := by
        unfold d m
        rw [FinSum.sumC_add, hf, FinSum.sumC_neg, sumC_const, divides, add_neg_cancel]
    have he : cost b f = FinSum.sumC (s b) (fun i =>
        m * m + d i * d i + (m + m) * d i) := by
        apply FinSum.sumC_congr
        intro i
        let X := PE.var o
        let Y := PE.var TreeN.one
        let D := X + -Y
        exact polyCheck_sound (lookup [f i,m]) (show polyCheck
            (X*X) (Y*Y + D*D + (Y+Y)*D) = true from by decide +kernel)
    rw [he, FinSum.sumC_add, FinSum.sumC_mul_left, hd, mul_zero, add_zero,
        FinSum.sumC_add, ← flat_cost]
    rfl

theorem minimum (x : QStar) (f : Child (s b) → QStar) (hf : FinSum.sumC (s b) f = x) :
    rho b * (x * x) ≤ cost b f := by
    rw [split b x f hf]
    exact le_add_of_nonneg_right (sumC_nonneg _ _ (fun _ => mul_self_nonneg _))

theorem unique (x : QStar) (f : Child (s b) → QStar) (hf : FinSum.sumC (s b) f = x) :
    cost b f = rho b * (x * x) ↔ ∀ i, f i = rho b * x := by
    constructor
    · intro h i
      have hz : cost b (fun j => f j + -(rho b * x)) = 𝟘 := by
          apply CRing.add_left_cancel (a := rho b * (x * x))
          rw [← split b x f hf, h, add_zero]
      have hi := sumC_eq_zero_nonneg _ _ (fun _ => mul_self_nonneg _) hz i
      match decEqK (f i) (rho b * x) with
      | isTrue he => exact he
      | isFalse he =>
        have hn : f i + -(rho b * x) ≠ 𝟘 := by
            intro hh
            apply he
            apply CRing.add_left_cancel (a := -(rho b * x))
            rw [add_comm _ (f i), hh, neg_add_cancel]
        exact False.elim (hn (TField.mul_left_cancel' hn (hi.trans (mul_zero _).symm)))
    · intro h
      rw [funext h, flat_cost]

variable (z : TreeZ) (l : TreeN) (hl : l ≠ o) (a : TreeN → QStar)
local notation "J" => omegaBalancedCylinderCharge b z l hl a

theorem native_step (c d : Child (s b)) (w : Word (Child (s b))) :
    J (d :: c :: w) = rho b * J (c :: w) := by
    have h : FinSum.sumC (s b) (fun e => J (e :: c :: w)) =
        FinSum.sumC (s b) (fun _ => J (d :: c :: w)) := by
        apply FinSum.sumC_congr
        intro e
        change omegaBalancedCylinderCurrent b z l hl a (c :: w) e =
            omegaBalancedCylinderCurrent b z l hl a (c :: w) d
        rw [omegaBalancedCylinderCurrent_exact, omegaBalancedCylinderCurrent_exact]
        rfl
    rw [omegaBalancedCylinderCharge_projective b z l hl a (c :: w), sumC_const] at h
    apply TField.mul_left_cancel' (LocalStar.ne_zero_of_pos (omegaNoteArity_positive b))
    change natCast (s b) * _ = natCast (s b) * (rho b * _)
    rw [divides]
    exact h.symm

theorem native_optimum (c : Child (s b)) (w : Word (Child (s b))) :
    cost b (fun d => J (d :: c :: w)) = rho b * (J (c :: w) * J (c :: w)) :=
    (unique b _ _ (omegaBalancedCylinderCharge_projective b z l hl a (c :: w))).mpr
        (fun d => native_step b z l hl a c d w)

theorem address (u : Word (Child (s b))) (c : Child (s b)) (w : Word (Child (s b))) :
    J (appL u (c :: w)) = c34Pow (rho b) (Word.depth u) * J (c :: w) := by
    induction u generalizing c w with
    | nil => exact (one_mul _).symm
    | cons d u ih =>
        cases u with
        | nil =>
            change J (d :: c :: w) = (𝟙 * rho b) * _
            rw [one_mul, native_step]
        | cons e u =>
            change J (d :: e :: appL u (c :: w)) =
                (c34Pow (rho b) (Word.depth (e :: u)) * rho b) * _
            rw [native_step, mul_comm (c34Pow _ _) (rho b), mul_assoc]
            have h := ih c w
            change J (e :: appL u (c :: w)) = _ at h
            rw [h]

end CNNA.CriticalSplit
