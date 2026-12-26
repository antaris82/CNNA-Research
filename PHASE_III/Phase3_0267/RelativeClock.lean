import Phase3_0267.ModeClock
import Phase3_0246.CR66c3a130ConeTime

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ModeClock
namespace CNNA.RelativeClock
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => r173RotationNorm
local notation "J" => CNNA.ModeClock.current
local notation "T" => compareRate

def ahead (x : C) : F := x.1*x.1+x.1*x.1
def behind (x : C) : F := x.2*x.2+x.2*x.2

theorem readings (x : C) : ahead x = D x+J x ∧ behind x = D x+ -(J x) := by
    unfold ahead behind r173RotationNorm CNNA.ModeClock.current
    constructor
    · rw [add_add_add_comm,add_neg_cancel,add_zero]
    · rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]

theorem time_from_motion (x : C) (hx : r173RotationUnit x) :
        (JointStep.plus x+ -JointStep.minus x)*(JointStep.plus x+ -JointStep.minus x)
            + J x*J x = 𝟙 := by
    change D x = 𝟙 at hx
    rw [rate_from_ports,add_comm,quadratures,hx,one_mul]

theorem null_clock_product (x : C) : ahead x*behind x = T x*T x := by
    let X := PE.var o
    let Y := PE.var (s o)
    exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
        ((X*X+X*X)*(Y*Y+Y*Y)) ((X*Y+X*Y)*(X*Y+X*Y)) = true from by decide +kernel)

theorem positive_pair (l r : F) (hl : 𝟘 ≤ l) (hr : 𝟘 ≤ r) (ht : 𝟘 < l*r) : 𝟘 < l := by
    have hh := TreeR.add_lt_add_right r (TreeR.zero_lt_one (K := QStar))
    rw [zero_add] at hh
    have hm := TreeR.mul_le_mul_of_nonneg_left hl
        (show r ≤ 𝟙+r from by
            have hi := TreeR.add_le_add_right r (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar)))
            rw [zero_add] at hi
            exact hi)
    exact c109_pos_of_mul_pos (TreeR.lt_of_le_of_lt hr hh) (TreeR.lt_of_lt_of_le ht hm)

theorem native_boost (x : C) (ht : 𝟘 < T x) :
        ∃ g : ResponseCone.Boost, g.u*T x = ahead x ∧ g.v*T x = behind x := by
    have hl := c109_add_nonneg (c109_mul_self_nonneg x.1) (c109_mul_self_nonneg x.1)
    have hr := c109_add_nonneg (c109_mul_self_nonneg x.2) (c109_mul_self_nonneg x.2)
    have hp : 𝟘 < ahead x*behind x := by rw [null_clock_product]; exact TreeR.mul_pos ht ht
    have ha := positive_pair _ _ hl hr hp
    have hb := positive_pair _ _ hr hl (by rw [mul_comm]; exact hp)
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := T x) (Or.inr ht)
    have hi' : 𝟘 < i := c109_pos_of_mul_pos ht (by rw [mul_comm,hi]; exact TreeR.zero_lt_one)
    have hu : ahead x*i*(behind x*i) = 𝟙 := by
        rw [mul_mul_mul_comm (ahead x) i (behind x),null_clock_product,
            mul_mul_mul_comm (T x) (T x) i,hi,one_mul]
    refine ⟨⟨ahead x*i,behind x*i,TreeR.mul_pos ha hi',TreeR.mul_pos hb hi',hu⟩,?_,?_⟩
    · change ahead x*i*T x = ahead x
      rw [mul_assoc,mul_comm i,hi,mul_one]
    · change behind x*i*T x = behind x
      rw [mul_assoc,mul_comm i,hi,mul_one]

theorem moving_mode (p m e : F) (x : C) (he : eigen p m e x) (hu : r173RotationUnit x)
        (hm : 𝟘 < m) (hp : 𝟘 < e) :
        e*J x = p ∧ e*T x = m ∧ 𝟘 < T x ∧
        ∃ g : ResponseCone.Boost, g.u*T x = 𝟙+J x ∧ g.v*T x = 𝟙+ -(J x) := by
    change D x = 𝟙 at hu
    have hj := current_response _ _ _ _ he
    have ht := rate_response _ _ _ _ he
    rw [hu,mul_one] at hj ht
    have hv : 𝟘 < T x := c109_pos_of_mul_pos hp (by rw [mul_comm,ht]; exact hm)
    obtain ⟨g,hl,hr⟩ := native_boost x hv
    rw [(readings x).1,hu] at hl
    rw [(readings x).2,hu] at hr
    exact ⟨hj,ht,hv,g,hl,hr⟩

def relDen (x y : C) := 𝟙+ -(J x*J y)
def relNum (x y : C) := J x+ -(J y)
def relRate (x y : C) := T x*T y

theorem relative_pair (x y : C) (hx : r173RotationUnit x) (hy : r173RotationUnit y) :
        relDen x y*relDen x y = relNum x y*relNum x y + relRate x y*relRate x y := by
    have aux (w : C) (hw : r173RotationUnit w) : T w*T w = 𝟙+ -(J w*J w) := by
        change D w = 𝟙 at hw
        have h := quadratures w
        rw [hw,one_mul] at h
        rw [← h,add_comm (J w*J w),add_assoc,add_neg_cancel,add_zero]
    unfold relDen relNum relRate
    rw [mul_mul_mul_comm (T x) (T y) (T x),aux x hx,aux y hy]
    let X := PE.var o
    let Y := PE.var (s o)
    exact polyCheck_sound (lookup [J x,J y]) (show polyCheck
        ((PE.one+ -(X*Y))*(PE.one+ -(X*Y)))
        ((X+ -Y)*(X+ -Y)+(PE.one+ -(X*X))*(PE.one+ -(Y*Y))) = true from by decide +kernel)

end CNNA.RelativeClock
