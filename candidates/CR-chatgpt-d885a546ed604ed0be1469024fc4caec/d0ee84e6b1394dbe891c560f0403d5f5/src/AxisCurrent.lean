import Phase3_0126.SpinFaithfulness
import Phase3_0252.CRbb48f6c0LoopScreenBridge
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.LoopCharacters CNNA.NullScreen
namespace CNNA.AxisCurrent

local notation "N" => OmegaNode TreeN.zero
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "R" => r173RotationNorm
local notation "J" => r173RotationInv
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "O" => ((𝟘,𝟘) : C)
local notation "V" => R175Coordinates
local notation "L" => Quat.hmulS (𝟙 : K)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def encode (x : Plane) : Quat.H4 K := ⟨x.1.1,x.1.2,x.2.1,-x.2.2⟩
def rotor (q : C) := encode (q,O)
def amp (x : Plane) : C := P x.1 (J x.2)
def twice (a : C) : C := (a.1+a.1,a.2+a.2)
def current (x : Plane) : V :=
    ⟨R x.1+R x.2,R x.1+ -(R x.2),(twice (amp x)).1,(twice (amp x)).2⟩
def common (q : C) (x : Plane) : Plane := (P q x.1,P q x.2)

theorem left_action (q : C) (x : Plane) : L (rotor q) (encode x) = encode (diagonal q x) := by
    apply Quat.h4_ext <;>
        simp only [rotor,encode,diagonal,Quat.hmulS,Zorn.dot3,Zorn.crs,r173RotationMul,
            r173RotationInv,zero_mul,mul_zero,one_mul,zero_add,add_zero,neg_zero,mul_neg,
            neg_mul,neg_add,neg_neg]
    · rw [mul_comm x.1.1,add_comm]
    · rw [add_comm]

theorem on_frame (p : N) (F : R175Frame p) (q : C) (x : Plane) :
    p3ea_leftH p F (rotor q) (p3ea_writeH p F (encode x)) =
        p3ea_writeH p F (encode (diagonal q x)) := by
    rw [p3ea_leftH,p3ea_read_writeH,left_action]

theorem conjugate_product (q u : C) : J (P q u) = P (J q) (J u) := by
    apply Prod.ext <;>
        simp only [r173RotationInv,r173RotationMul,neg_add,neg_mul,mul_neg,neg_neg]

private theorem regroup (a b u v : C) : P (P a u) (P b v) = P (P a b) (P u v) := by
    rw [r173Rotation_mul_assoc,r173Rotation_mul_assoc a b,
        ← r173Rotation_mul_assoc u b v,r173Rotation_mul_comm u b,r173Rotation_mul_assoc b u v]

theorem square_character (q : C) (x : Plane) : amp (diagonal q x) = P (P q q) (amp x) := by
    unfold amp diagonal
    dsimp only
    rw [conjugate_product,show J (J q) = q from Prod.ext rfl (neg_neg _),regroup]

theorem common_invariant (q : C) (hq : r173RotationUnit q) (x : Plane) :
    current (common q x) = current x := by
    have e : amp (common q x) = amp x := by
        unfold amp common
        dsimp only
        rw [conjugate_product,regroup,r173Rotation_mul_inv q hq,r173Rotation_mul_comm,r173Rotation_mul_one]
    rw [current,e]
    change R q = 𝟙 at hq
    simp only [current,common,r173Rotation_norm_mul,hq,one_mul]

theorem covariance (q : C) (hq : r173RotationUnit q) (x : Plane) :
    current (diagonal q x) = (turn (P q q) (r173Rotation_mul_unit q q hq hq)).run (current x) := by
    have twice_mul (w v : C) : twice (P w v) = P w (twice v) := by
        apply Prod.ext <;> simp only [twice,r173RotationMul,left_distrib,neg_add] <;> rw [add_add_add_comm]
    rw [current,square_character,twice_mul]
    have hi := r173Rotation_inv_unit q hq
    change R q = 𝟙 at hq
    change R (J q) = 𝟙 at hi
    apply Cliff.v4_ext <;> simp only [turn,axis,current,diagonal,r173Rotation_norm_mul,hq,hi,one_mul]

theorem null_current (x : Plane) : metric (current x) (current x) = 𝟘 := by
    have h : R (amp x) = R x.1 * R x.2 := by
        rw [amp,r173Rotation_norm_mul]
        simp only [r173RotationNorm,r173RotationInv,neg_mul_neg]
    have e (a b : K) (w : C) :
        (a+b)*(a+b)+ -((a+ -b)*(a+ -b))+
            (-((w.1+w.1)*(w.1+w.1))+ -((w.2+w.2)*(w.2+w.2))) =
        (𝟙+𝟙)*((𝟙+𝟙)*(a*b+ -R w)) := by
        let i := PE.var o
        let j := PE.var (s o)
        let k := PE.var (s (s o))
        let l := PE.var (s (s (s o)))
        let d := PE.one+PE.one
        exact fast_sound (lookup [a,b,w.1,w.2]) (show fastCheck
            ((i+j)*(i+j)+ -((i+ -j)*(i+ -j))+(-((k+k)*(k+k))+ -((l+l)*(l+l))))
            (d*(d*(i*j+ -(k*k+l*l)))) = true from by decide +kernel)
    rw [formula]
    dsimp only [current,twice]
    rw [e,h,add_neg_cancel,mul_zero,mul_zero]

end CNNA.AxisCurrent
