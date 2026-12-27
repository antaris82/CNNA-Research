import CriticalBoundary

open CSR CRing TField TOField LocalStar LocalStar.Rootless PolyId
open CNNA.CriticalSplit CNNA.CriticalBoundary

namespace CNNA.CriticalAbel

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
variable (b : TreeN) (hb : TreeN.PathLT o b)

theorem at_most_one (hb : TreeN.PathLT o b) (d : TreeN) :
    c34Pow (rho b) d ≤ 𝟙 := by
    cases d with
    | nil => exact le_refl _
    | cons l d =>
        cases l
        rw [weight]
        exact le_of_lt (c34_weight_succ_lt_one (s b) (lt_add_of_pos_right (natCast_pos hb)) d)

def gap (r : QStar) (d : TreeN) := c34Pow (rho b) d + -c34Pow r d

theorem modulus (hb : TreeN.PathLT o b) (r : QStar) (hr : 𝟘 ≤ r) (hu : r ≤ rho b)
    (d : TreeN) : 𝟘 ≤ gap b r d ∧ gap b r d ≤ natCast d * (rho b + -r) := by
    have hl := add_le_add_right (-r) hu
    rw [add_neg_cancel] at hl
    have ha := at_most_one b hb TreeN.one
    change 𝟙 * rho b ≤ 𝟙 at ha
    rw [one_mul] at ha
    induction d with
    | nil =>
        change 𝟘 ≤ (𝟙 : QStar) + -𝟙 ∧ 𝟙 + -𝟙 ≤ 𝟘 * _
        rw [add_neg_cancel,zero_mul]
        exact ⟨le_refl _,le_refl _⟩
    | cons l d ih =>
        cases l
        have h : gap b r (s d) = c34Pow (rho b) d * (rho b + -r) + r * gap b r d := by
            let X := PE.var o
            let Y := PE.var TreeN.one
            let A := PE.var TreeN.two
            let R := PE.var (s TreeN.two)
            exact polyCheck_sound (lookup [c34Pow (rho b) d,c34Pow r d,rho b,r]) (show polyCheck
                (X*A + -(Y*R)) (X*(A + -R)+R*(X + -Y)) = true from by decide +kernel)
        change 𝟘 ≤ gap b r (s d) ∧ gap b r (s d) ≤ natCast (s d) * _
        rw [h]
        constructor
        · have e := add_le_add (mul_nonneg (c34_pow_nonneg (le_of_lt (positive b)) d) hl)
              (mul_nonneg hr ih.1)
          rw [zero_add] at e
          exact e
        · have h1 := mul_le_mul_of_nonneg_right hl (at_most_one b hb d)
          have h2 := mul_le_mul_of_nonneg_right ih.1 (le_trans hu ha)
          rw [one_mul] at h2
          change _ ≤ (𝟙 + natCast d) * _
          rw [right_distrib]
          exact add_le_add h1 (le_trans h2 ih.2)

theorem uniform_tail (hb : TreeN.PathLT o b) (r : QStar) (hr : 𝟘 ≤ r) (hu : r ≤ rho b)
    (ht : gWordRatio b r < 𝟙) (e : QStar) (he : 𝟘 < e)
    (t : TreeN) (hs : TreeN.PathLE (gWordDepth b r e) t) (d : TreeN) :
    ∃ a : QStar, 𝟘 ≤ a ∧ a < e ∧
        gWordUnit b r * cylinder b r d t + a + gap b r d = omegaSectorCylinderWeight (s b) d := by
    have hm := modulus b hb r hr hu d
    have hx := add_le_add_right (c34Pow r d) hm.1
    unfold gap at hx
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hx
    have hy := c34_pow_nonneg (mul_nonneg (natCast_nonneg (s b)) hr) t
    have h := mul_le_mul_of_nonneg_right hy (le_trans hx (at_most_one b hb d))
    rw [one_mul] at h
    refine ⟨c34Pow r d * c34Pow (gWordRatio b r) t,
        mul_nonneg (c34_pow_nonneg hr d) hy,lt_of_le_of_lt h (g_word_tail b r e hr ht he t hs),?_⟩
    rw [cylinder,mul_left_comm (gWordUnit b r),← left_distrib,g_word_normalized_remainder b hb,
        mul_one,gap,add_left_comm,add_neg_cancel,add_zero,weight]

end CNNA.CriticalAbel
