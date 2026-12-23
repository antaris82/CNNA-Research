import Unit15TGate
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.OmegaCellTreeN
open LocalStar.Rootless.PortBridge CNNA.PaperFNativeSampling
namespace CNNA.PaperEUnit.Transport

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "minus" => omegaHaarCompletion_difference
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "two" => TreeN.two
local notation "X" => r179ComplexScale
local notation "ca" => ffRecordSelfAmplitude apparatus u
local notation "a" => ca*ca*ca
local notation "b" => -ca
local notation "d" => r84C_sqrtR (𝟙 + -weight)

set_option maxHeartbeats 620000
set_option maxRecDepth 8192
variable {p : N} (c : Site) (r : Setup p)

def pos (v : C) : C := (-v.2,v.1)
def rev (v : C) : C := (v.2,-v.1)

theorem port_turn (p : N) (v : C) :
    PaperEPrototype.extract p (PaperERotor.J p (PaperERotor.plane p v)) = pos v := by
    rw [PaperERotor.J_plane,PaperERotor.read_plane]
    rfl

theorem rev_turn (p : N) (v : C) :
    exch (PaperEPrototype.extract p (PaperERotor.J p (PaperERotor.plane p (exch v)))) = rev v := by
    rw [port_turn]
    rfl

theorem pos_skew (v w : C) : dot (pos v) w = -dot (pos w) v := by
    change -v.2*w.1 + v.1*w.2 = -(-w.2*v.1+w.1*v.2)
    rw [neg_add,neg_mul,neg_mul,neg_neg,mul_comm w.2,mul_comm w.1,add_comm]

theorem rev_skew (v w : C) : dot (rev v) w = -dot (rev w) v := by
    change v.2*w.1 + -v.1*w.2 = -(w.2*v.1 + -w.1*v.2)
    rw [neg_add,neg_mul,neg_mul,neg_neg,mul_comm w.2,mul_comm w.1,add_comm]

theorem axes (v : C) :
    rev (first v) = first (pos v) ∧ rev (second v) = second (pos v) ∧ pos (rest v) = rest (pos v) := by
    simp only [first,second,rest,remnant,rev,pos,exch,r179ComplexScale,mul_neg,and_self]

def skew (j : Ports p → Ports p) := ∀ x y, pair (j x) y = -pair (j y) x

theorem skew_add {j : Ports p → Ports p} (h : skew j) (x y : Ports p) :
    j (plus x y) = plus (j x) (j y) := by
    apply separate
    intro w
    rw [pair_comm,pair_comm w,h,pair_plus (j x),h x,h y,pair_comm (j w),pair_plus,
       neg_add,pair_comm x,pair_comm y]

theorem skew_scale {j : Ports p → Ports p} (h : skew j) (x : Ports p) (e : F) :
    j (scale x e) = scale (j x) e := by
    apply separate
    intro w
    rw [pair_comm,pair_comm w,h,pair_comm (j w),pair_scale,pair_scale,h x,mul_neg,pair_comm x]

theorem dot_unique {x y : C} (h : ∀ v, dot v x = dot v y) : x = y := by
    have e := h (𝟙,𝟘)
    have f := h (𝟘,𝟙)
    simp only [dot,one_mul,zero_mul,zero_add,add_zero] at e f
    exact Prod.ext e f

theorem commute {j : Ports p → Ports p} (h : skew j)
    (hj : ∀ v, j (changeBy c r v) = changeBy c r (pos v)) (x : Ports p) :
    j (gate c r x) = gate c r (j x) := by
    have he : pos (amount c r x) = amount c r (j x) := by
        apply dot_unique
        intro v
        have eq := h x (changeBy c r v)
        rw [pair_comm,hj,change_test,change_test,neg_neg] at eq
        rw [dot_comm,pos_skew,← eq,neg_neg]
    rw [gate,gate,skew_add h,hj,he]

end CNNA.PaperEUnit.Transport
