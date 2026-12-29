import Phase3_0226.CL224JoinedSchur
import Rootless_Global.G102AdjacentStarOverlap

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.ResponseConductance
open JoinedSchur
local notation "F" => QStar
set_option maxHeartbeats 600000

variable (L R : Side)

def drive := sumL L.ids L.values
def degree := 𝟙 + size L
def det := degree L * degree R + -𝟙
def first := inv (degree R)
def cross := inv (det L R)
def joint := cross L R * degree L
def entry (w u : F) := u + -w
def cosine (w : F) := -w * inv (𝟙 + -w)

theorem deg_pos : 𝟘 < degree L :=
    lt_trans (zero_lt_one (K := F)) (lt_add_of_pos_right (size_pos L))

theorem det_split : det L R = size L + degree L * size R := by
    unfold det degree
    rw [left_distrib,mul_one,add_right_comm,add_comm 𝟙,add_sub_cancel_right]

theorem det_pos : 𝟘 < det L R := by
    rw [det_split]
    exact lt_trans (size_pos L) (lt_add_of_pos_right (mul_pos (deg_pos L) (size_pos R)))

theorem first_pos : 𝟘 < first R := inv_pos (deg_pos R)
theorem cross_pos : 𝟘 < cross L R := inv_pos (det_pos L R)
theorem joint_pos : 𝟘 < joint L R := mul_pos (cross_pos L R) (deg_pos L)

theorem cancel {a x y : F} (ha : 𝟘 < a) (h : a*x = a*y) : x = y := by
    have e := congrArg (fun z => inv a * z) h
    change inv a * (a*x) = inv a * (a*y) at e
    rwa [←mul_assoc,←mul_assoc,mul_comm (inv a),mul_inv_self (ne_of_lt ha).symm,
        one_mul,one_mul] at e

theorem drive_eq : size L * mean L = drive L := by
    change size L * (inv (size L) * drive L) = _
    rw [←mul_assoc,mul_inv_self (ne_of_lt (size_pos L)).symm,one_mul]

theorem local_step (x : F) : update R x = first R * (x + drive R) := by
    unfold update
    rw [drive_eq]
    rfl

theorem first_eq : degree R * first R = 𝟙 := mul_inv_self (ne_of_lt (deg_pos R)).symm

theorem local_balance (x : F) : degree R * update R x = x + drive R := by
    rw [local_step,←mul_assoc,first_eq,one_mul]

theorem joint_balance :
        degree L * left L R = right L R + drive L ∧
        degree R * right L R = left L R + drive R := by
    constructor
    · have h := local_balance L (right L R)
      rwa [(fixed L R).1] at h
    · have h := local_balance R (left L R)
      rwa [(fixed L R).2] at h

theorem joint_eq : det L R * joint L R = degree L := by
    unfold joint cross
    rw [←mul_assoc,mul_inv_self (ne_of_lt (det_pos L R)).symm,one_mul]

theorem solve_right :
        right L R = cross L R * drive L + joint L R * drive R := by
    apply cancel (det_pos L R)
    rw [left_distrib,←mul_assoc,←mul_assoc,joint_eq]
    have hc : det L R * cross L R = 𝟙 := mul_inv_self (ne_of_lt (det_pos L R)).symm
    rw [hc,one_mul]
    unfold det
    rw [sub_mul,one_mul,mul_assoc,(joint_balance L R).2,left_distrib,
        (joint_balance L R).1,add_right_comm,add_comm (right L R),add_sub_cancel_right]

def terminal (i : TreeN) (y : F) := R.values i + -y

theorem column (hl : drive L = 𝟘) (hr : drive R = 𝟙) (i : TreeN) :
        terminal R i (update R 𝟘) = entry (first R) (R.values i) ∧
        terminal R i (right L R) = entry (joint L R) (R.values i) := by
    unfold terminal entry
    rw [solve_right,hl,hr,mul_zero,mul_one,zero_add,local_step,hr,zero_add,mul_one]
    exact ⟨rfl,rfl⟩

theorem pair_column (hl : drive L = 𝟘) (hr : drive R = 𝟙) (i j : TreeN)
        (hi : R.values i = 𝟙) (hj : R.values j = 𝟘) :
        (terminal R i (update R 𝟘),terminal R j (update R 𝟘)) = (𝟙 + -first R,-first R) ∧
        (terminal R i (right L R),terminal R j (right L R)) = (𝟙 + -joint L R,-joint L R) := by
    rw [(column L R hl hr i).1,(column L R hl hr i).2,
        (column L R hl hr j).1,(column L R hl hr j).2,hi,hj]
    unfold entry
    rw [zero_add,zero_add]
    exact ⟨rfl,rfl⟩

theorem joint_return : joint L R = first R + gain L R * joint L R := by
    apply cancel (deg_pos R)
    rw [left_distrib,first_eq,←mul_assoc]
    have h : degree R * gain L R = first L := by
        change degree R * (first L * first R) = _
        rw [mul_left_comm,first_eq,mul_one]
    rw [h]
    apply cancel (deg_pos L)
    rw [left_distrib,mul_one,←mul_assoc (degree L) (first L),first_eq,one_mul,←mul_assoc]
    have e := joint_eq L R
    unfold det at e
    rw [sub_mul,one_mul] at e
    exact eq_add_of_sub_eq e

theorem strict_change : first R < joint L R := by
    have a : first R < first R + gain L R * joint L R :=
        lt_add_of_pos_right (mul_pos (gain_bounds L R).1 (joint_pos L R))
    rwa [←joint_return] at a

end LocalStar.Rootless.ResponseConductance
