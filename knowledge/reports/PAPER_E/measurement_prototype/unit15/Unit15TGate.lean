import Unit15TCarrier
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

def pull (t e l h : C) :=
    cadd t (cneg (cadd (cadd (first e) (second l)) (rest h)))

def amount (x : Ports p) : C := pull (tape p c x.src o)
    (cell p r.c x.early r.z) (cell p r.c x.late r.z) (cell p r.c x.lost r.z)

def gate (x : Ports p) := plus x (changeBy c r (amount c r x))

private theorem dot_sum (x y z : C) :
    dot x (cadd y z) = dot x y + dot x z := by
    change x.1*(y.1+z.1) + x.2*(y.2+z.2) = _
    rw [left_distrib,left_distrib,add_add_add_comm]
    rfl

private theorem dot_neg (x y : C) : dot x (cneg y) = -dot x y := by
    change x.1*(-y.1)+x.2*(-y.2) = -(x.1*y.1+x.2*y.2)
    rw [mul_neg,mul_neg,neg_add]

private theorem dot_down (x y : C) (h : F) : dot x (X h y) = dot (X h x) y := by
    change x.1*(h*y.1)+x.2*(h*y.2) = h*x.1*y.1+h*x.2*y.2
    rw [mul_assoc,mul_assoc,mul_left_comm x.1,mul_left_comm x.2]

private theorem dot_swap (x y : C) (h : F) :
    dot x (X h (exch y)) = dot (X h (exch x)) y := by
    rw [dot_down,dot,add_comm]
    rfl

theorem change_test (v : C) (x : Ports p) :
    pair (changeBy c r v) x = -dot v (amount c r x) := by
    dsimp only [pair,changeBy,amount,pull]
    rw [omegaHaarCompletion_pair_neg_left,head_pair,slot_read,slot_read,slot_read,
        dot_sum,dot_neg,dot_sum,dot_sum,neg_add,neg_neg]
    unfold first second rest remnant
    rw [dot_swap,dot_swap,dot_down]

theorem test_gate (x y : Ports p) :
    pair (gate c r x) y = pair x y + -dot (amount c r x) (amount c r y) := by
    rw [gate,pair_plus,change_test]

theorem adjoint (x y : Ports p) :
    pair (gate c r x) y = pair x (gate c r y) := by
    rw [pair_comm x,test_gate,test_gate,pair_comm y,dot_comm]

theorem isometry (x y : Ports p) : pair (gate c r x) (gate c r y) = pair x y := by
    rw [gate,gate,pair_plus,pair_comm x,pair_plus,pair_comm y x,change_test,
        pair_comm (changeBy _ _ _),pair_plus,pair_comm y (changeBy _ _ _),
        change_test,change_pair,dot_comm (amount c r y),add_assoc,
        ← add_assoc (-(dot _ _)),add_assoc (-(dot _ _)),← add_assoc (-(dot _ _)) (dot _ _),
        neg_add_cancel,zero_add,neg_add_cancel,add_zero]

theorem inverse (x : Ports p) : gate c r (gate c r x) = x := by
    apply separate
    intro w
    rw [← adjoint,isometry]

theorem additive (x y : Ports p) : gate c r (plus x y) = plus (gate c r x) (gate c r y) := by
    apply separate
    intro w
    rw [← adjoint,pair_comm,pair_plus,pair_comm w,pair_plus,adjoint,adjoint]

theorem homogeneous (x : Ports p) (h : F) : gate c r (scale x h) = scale (gate c r x) h := by
    apply separate
    intro w
    rw [← adjoint,pair_comm,pair_scale,pair_comm w,pair_scale,adjoint]

end CNNA.PaperEUnit.Transport
