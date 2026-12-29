import EffectiveStar

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.ResponseConductance
open JoinedSchur
local notation "F" => QStar
set_option maxHeartbeats 600000

theorem gap {a b : F} (h : a < b) : 𝟘 < b + -a := by
    have e := add_lt_add_right (-a) h
    rwa [add_neg_cancel] at e

theorem less {a b : F} (h : 𝟘 < b + -a) : a < b := by
    have e := add_lt_add_right a h
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at e

theorem scale {a b c : F} (hc : 𝟘 < c) (h : a < b) : c*a < c*b := by
    apply less
    rw [←mul_sub]
    exact mul_pos hc (gap h)

theorem pos_factor {a b : F} (ha : 𝟘 < a) (h : 𝟘 < a*b) : 𝟘 < b := by
    have e := mul_pos (inv_pos ha) h
    rwa [←mul_assoc,mul_comm (inv a),mul_inv_self (ne_of_lt ha).symm,one_mul] at e

theorem angle_order {x y : F} (h : x < y) (hy : y < 𝟙) : cosine y < cosine x := by
    have a := gap (lt_trans h hy)
    have b := gap hy
    apply less
    apply pos_factor a
    apply pos_factor b
    have ax : (𝟙 + -x) * cosine x = -x := by
        unfold cosine
        rw [mul_left_comm,mul_inv_self (ne_of_lt a).symm,mul_one]
    have ay : (𝟙 + -y) * cosine y = -y := by
        unfold cosine
        rw [mul_left_comm,mul_inv_self (ne_of_lt b).symm,mul_one]
    rw [mul_sub,ax,mul_sub,mul_left_comm _ _ (cosine y),ay,sub_mul,sub_mul,one_mul,
        one_mul,mul_neg,mul_neg,neg_neg,neg_neg,neg_add,neg_neg,
        mul_comm y x,add_add_add_comm,add_neg_cancel,add_zero,add_comm]
    exact gap h

variable (L R : Side)

theorem joint_small (hm : 𝟙 + 𝟙 ≤ size R) : joint L R + joint L R < 𝟙 := by
    have t := mul_le_mul_of_nonneg_left (le_of_lt (deg_pos L)) hm
    rw [left_distrib,mul_one] at t
    have q : degree L + degree L < det L R := by
        rw [det_split,add_comm (size L)]
        exact lt_of_le_of_lt t (lt_add_of_pos_right (size_pos L))
    apply less
    apply pos_factor (det_pos L R)
    rw [mul_sub,mul_one,left_distrib,joint_eq]
    exact gap q

theorem joint_below (hm : 𝟙 + 𝟙 ≤ size R) : joint L R < 𝟙 :=
    lt_trans (lt_add_of_pos_right (joint_pos L R)) (joint_small L R hm)

theorem angle_change (hm : 𝟙 + 𝟙 ≤ size R) : cosine (joint L R) < cosine (first R) :=
    angle_order (strict_change L R) (joint_below L R hm)

def sweep (y : F) := update R (update L y)

def observed : TreeN → F
    | [] => update R 𝟘
    | _::k => sweep L R (observed k)

theorem sweep_delta (x y : F) :
        sweep L R x + -sweep L R y = gain L R * (x + -y) := by
    unfold sweep gain
    rw [update_error,update_error,←mul_assoc,mul_comm (inv (𝟙 + size R))]

theorem fixed_right : sweep L R (right L R) = right L R := by
    unfold sweep
    rw [(fixed L R).1,(fixed L R).2]

theorem response_gap (k : TreeN) :
        right L R + -sweep L R (observed L R k) = gain L R * (right L R + -observed L R k) := by
    have h := sweep_delta L R (right L R) (observed L R k)
    rwa [fixed_right] at h

theorem rising {y : F} (h : y < right L R) :
        y < sweep L R y ∧ sweep L R y < right L R := by
    have e := sweep_delta L R (right L R) y
    rw [fixed_right] at e
    constructor
    · have he := scale (gap h) (gain_bounds L R).2
      rw [mul_comm _ (gain L R),←e,mul_one] at he
      have z := add_lt_add_left (-(right L R)) he
      rw [←add_assoc,←add_assoc,neg_add_cancel,zero_add,zero_add] at z
      have t := neg_lt_neg z
      rwa [neg_neg,neg_neg] at t
    · apply less
      rw [e]
      exact mul_pos (gain_bounds L R).1 (gap h)

theorem observed_bounds (hl : drive L = 𝟘) (hr : drive R = 𝟙) (k : TreeN) :
        𝟘 < observed L R k ∧ observed L R k < right L R := by
    induction k with
    | nil =>
        rw [observed,local_step,hr,zero_add,mul_one,solve_right,hl,hr,mul_zero,
            mul_one,zero_add]
        exact ⟨first_pos R,strict_change L R⟩
    | cons a k ih =>
        rw [observed]
        obtain ⟨u,v⟩ := rising L R ih.2
        exact ⟨lt_trans ih.1 u,v⟩

theorem alternating_change (hl : drive L = 𝟘) (hr : drive R = 𝟙)
        (hm : 𝟙 + 𝟙 ≤ size R) (k : TreeN) :
        let a := observed L R k
        let b := sweep L R a
        𝟘 < a ∧ a < b ∧ b < joint L R ∧
        cosine (joint L R) < cosine b ∧ cosine b < cosine a := by
    intro a b
    obtain ⟨t,h⟩ := observed_bounds L R hl hr k
    obtain ⟨u,v⟩ := rising L R h
    rw [solve_right,hl,hr,mul_zero,mul_one,zero_add] at v
    have z := joint_below L R hm
    exact ⟨t,u,v,angle_order v z,angle_order u (lt_trans v z)⟩

end LocalStar.Rootless.ResponseConductance
