import ResponseReturn
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.ResponseConductance
open JoinedSchur
local notation "F" => QStar
set_option maxHeartbeats 600000

variable (L R : Side)

theorem solve_left :
        left L R = cross L R * drive R + joint R L * drive L := by
    apply cancel (det_pos L R)
    have h : det L R = det R L := by unfold det; rw [mul_comm]
    have hc : det L R * cross L R = 𝟙 := mul_inv_self (ne_of_lt (det_pos L R)).symm
    rw [left_distrib,←mul_assoc,←mul_assoc,hc,one_mul,h,joint_eq]
    unfold det
    rw [sub_mul,one_mul,mul_assoc,(joint_balance L R).1,left_distrib,
        (joint_balance L R).2,add_right_comm,add_comm (left L R),add_sub_cancel_right]

theorem triangle (hl : drive L = 𝟙) (hr : drive R = 𝟘)
        (i j : TreeN) (hi : R.values i = 𝟘) (hj : R.values j = 𝟘) :
        terminal R i (right L R) = -cross L R ∧
        terminal R j (right L R) = -cross L R ∧
        𝟘 < cross L R ∧ 𝟘 < joint L R := by
    unfold terminal
    rw [solve_right,hl,hr,mul_one,mul_zero,add_zero,hi,hj,zero_add]
    exact ⟨rfl,rfl,cross_pos L R,joint_pos L R⟩

def row (w a b : F) := a + -(w*(a+b))
def form (w a b x y : F) := x*row w a b + y*row w b a

theorem pair_action (hl : drive L = 𝟘) (i j : TreeN)
        (hr : drive R = R.values i + R.values j) :
        let a := R.values i
        let b := R.values j
        terminal R i (update R 𝟘) = row (first R) a b ∧
        terminal R j (update R 𝟘) = row (first R) b a ∧
        terminal R i (right L R) = row (joint L R) a b ∧
        terminal R j (right L R) = row (joint L R) b a := by
    intro a b
    unfold terminal row
    rw [local_step,zero_add,solve_right,hl,mul_zero,zero_add,hr,add_comm b a]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem pairing (w a b x y : F) :
        form w a b x y = x*a + y*b + -(w*((x+y)*(a+b))) := by
    unfold form row
    rw [add_comm b a,mul_sub,mul_sub,add_add_add_comm,←neg_add,←right_distrib,
        mul_left_comm (x+y)]

theorem symmetric (w a b x y : F) : form w a b x y = form w x y a b := by
    rw [pairing,pairing,mul_comm x a,mul_comm y b,mul_comm (x+y)]

theorem contrast (w a : F) : row w a (-a) = a ∧ row w (-a) a = -a := by
    unfold row
    rw [add_neg_cancel,neg_add_cancel,mul_zero,neg_zero,add_zero,add_zero]
    exact ⟨rfl,rfl⟩

theorem normalized {w : F} (h : w < 𝟙) :
        let d := form w 𝟙 𝟘 𝟙 𝟘
        𝟘 < d ∧ form w 𝟘 𝟙 𝟘 𝟙 = d ∧ form w 𝟙 𝟘 𝟘 𝟙 = -w ∧
        form w 𝟙 𝟘 𝟘 𝟙 = cosine w * d := by
    intro d
    have e : d = 𝟙 + -w := by
        unfold d form row
        rw [one_mul,zero_mul,add_zero,add_zero,mul_one]
    rw [e]
    unfold form row cosine
    rw [zero_mul,one_mul,zero_add,zero_mul,one_mul,zero_add,add_zero,zero_add,
        mul_one,zero_add,mul_assoc,mul_comm (inv _),mul_inv_self (ne_of_lt (gap h)).symm,mul_one,mul_one]
    exact ⟨gap h,rfl,rfl,rfl⟩

theorem sweep_drive (hl : drive L = 𝟘) (y : F) :
        sweep L R y = first R * drive R + gain L R * y := by
    unfold sweep
    rw [local_step,local_step,hl,add_zero,add_comm _ (drive R),left_distrib,
        ←mul_assoc (first R) (first L),mul_comm (first R) (first L)]
    rfl

def weight : TreeN → F
    | [] => first R
    | _::k => first R + gain L R * weight k

theorem propagated (hl : drive L = 𝟘) (k : TreeN) :
        observed L R k = weight L R k * drive R := by
    induction k with
    | nil => rw [observed,local_step,zero_add,weight]
    | cons a k ih => rw [observed,sweep_drive L R hl,ih,weight,right_distrib,mul_assoc]

theorem moving_pair (hl : drive L = 𝟘) (k : TreeN) (i j : TreeN)
        (hr : drive R = R.values i + R.values j) :
        let w := weight L R k
        let a := R.values i
        let b := R.values j
        terminal R i (observed L R k) = row w a b ∧
        terminal R j (observed L R k) = row w b a := by
    intro w a b
    unfold terminal row
    rw [propagated L R hl,hr,add_comm b a]
    exact ⟨rfl,rfl⟩

open LocalStar.PolyId

theorem form_identity (w a b : F) :
        form w a b a b = (𝟙 + -(w+w))*(a*a + b*b) + w*((a + -b)*(a + -b)) := by
    rw [pairing]
    let W := PE.var TreeN.zero
    let A := PE.var (TreeN.succ TreeN.zero)
    let B := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
    exact polyCheck_sound (lookup [w,a,b])
        (show polyCheck (A*A + B*B + -(W*((A+B)*(A+B))))
            ((PE.one + -(W+W))*(A*A + B*B) + W*((A + -B)*(A + -B))) = true from by decide +kernel)

theorem form_positive {w : F} (hw : 𝟘 < w) (hs : w+w < 𝟙)
        {a b : F} (h : a ≠ 𝟘 ∨ b ≠ 𝟘) : 𝟘 < form w a b a b := by
    have e : 𝟘 < a*a + b*b := by
        rcases h with ha | hb
        · exact lt_of_lt_of_le (mul_self_pos ha) (le_add_of_nonneg_right (mul_self_nonneg b))
        · rw [add_comm]
          exact lt_of_lt_of_le (mul_self_pos hb) (le_add_of_nonneg_right (mul_self_nonneg a))
    rw [form_identity]
    exact lt_of_lt_of_le (mul_pos (gap hs) e)
        (le_add_of_nonneg_right (mul_nonneg (le_of_lt hw) (mul_self_nonneg _)))

theorem cycle_form (hl : drive L = 𝟘) (hr : drive R = 𝟙)
        (hm : 𝟙 + 𝟙 ≤ size R) (k : TreeN) {a b : F} (h : a ≠ 𝟘 ∨ b ≠ 𝟘) :
        𝟘 < form (observed L R k) a b a b ∧ 𝟘 < form (joint L R) a b a b := by
    obtain ⟨hp,hq⟩ := observed_bounds L R hl hr k
    rw [solve_right,hl,hr,mul_zero,mul_one,zero_add] at hq
    have hu := joint_small L R hm
    have hs := lt_trans (add_lt_add_right _ hq) (add_lt_add_left _ hq)
    exact ⟨form_positive hp (lt_trans hs hu) h,form_positive (joint_pos L R) hu h⟩

end LocalStar.Rootless.ResponseConductance
