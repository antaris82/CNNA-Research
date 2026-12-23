import Live14Omega
import Rot13Port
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

def exch (v : C) : C := (v.2,v.1)
def dot (v w : C) := v.1*w.1 + v.2*w.2
def first (v : C) := X a (exch v)
def second (v : C) := X b (exch v)
def rest (v : C) := remnant v

theorem signs (p : N) (v : C) :
    writePair p v two = first v ∧ writePair p v (s two) = second v := by
    have ne (r : F) : -(r*(-v.2)) = r*v.2 := by rw [mul_neg,neg_neg]
    have x := (all_writes p apparatus u rfl (TreeN.zero_le u) v.1 (-v.2) false).2.2
    have y := (all_writes p apparatus u rfl (TreeN.zero_le u) v.1 (-v.2) true).2.2
    unfold writePair PaperETrigger.row
    dsimp only
    rw [x.1,y.1,x.2.1,y.2.1]
    exact ⟨Prod.ext (ne a) rfl,Prod.ext (ne b) rfl⟩

theorem dot_comm (v w : C) : dot v w = dot w v := by
    rw [dot,dot,mul_comm v.1,mul_comm v.2]

theorem dot_scale (h : F) (v w : C) : dot (X h v) (X h w) = h*h*dot v w := by
    change h*v.1*(h*w.1)+h*v.2*(h*w.2) = h*h*(v.1*w.1+v.2*w.2)
    rw [mul_mul_mul_comm,mul_mul_mul_comm h v.2,left_distrib]

theorem dot_exch (v w : C) : dot (exch v) (exch w) = dot v w := add_comm _ _

theorem coeff : a*a + b*b + d*d = (𝟙 : F) := by
    have e := split_cost apparatus.node r173RotationOne
    rw [(signs _ _).1,(signs _ _).2] at e
    change dot (X a (exch r173RotationOne)) (X a (exch r173RotationOne)) +
        dot (X b (exch r173RotationOne)) (X b (exch r173RotationOne)) +
        dot (X d r173RotationOne) (X d r173RotationOne) = dot r173RotationOne r173RotationOne at e
    have h : dot r173RotationOne r173RotationOne = 𝟙 := r173Rotation_one_unit
    rw [dot_scale,dot_scale,dot_scale,dot_exch,h,mul_one,mul_one,mul_one] at e
    exact e

theorem split_pair (v w : C) :
    dot (first v) (first w) + dot (second v) (second w) + dot (rest v) (rest w) = dot v w := by
    rw [first,first,second,second,rest,rest,remnant,remnant,dot_scale,dot_scale,dot_scale,
        dot_exch,← right_distrib,← right_distrib,coeff,one_mul]

end CNNA.PaperEUnit.Transport
