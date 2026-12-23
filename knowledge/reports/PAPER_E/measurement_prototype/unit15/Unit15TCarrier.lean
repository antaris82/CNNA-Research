import Unit15TSign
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

structure Ports (p : N) where
  src : H p
  early : H p
  late : H p
  lost : H p

variable (x y z : Ports p)

def pair : F := B p x.src y.src +
  (B p x.early y.early + B p x.late y.late + B p x.lost y.lost)

def plus : Ports p := ⟨A p x.src y.src,A p x.early y.early,A p x.late y.late,A p x.lost y.lost⟩

def scale (h : F) : Ports p :=
    ⟨W p h x.src,W p h x.early,W p h x.late,W p h x.lost⟩

theorem pair_comm : pair x y = pair y x := by
    unfold pair
    rw [omegaHaarCompletion_pair_comm _ x.src,omegaHaarCompletion_pair_comm _ x.early,
        omegaHaarCompletion_pair_comm _ x.late,omegaHaarCompletion_pair_comm _ x.lost]

theorem pair_plus : pair (plus x y) z = pair x z + pair y z := by
    dsimp only [pair,plus]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
        add_add_add_comm (B p x.early _),add_add_add_comm (B p x.early _ + _),add_add_add_comm]

theorem pair_scale (h : F) : pair (scale x h) y = h*pair x y := by
    dsimp only [pair,scale]
    simp only [omegaHaarCompletion_pair_scale_left,left_distrib]

theorem separate (h : ∀ w, pair w x = pair w y) : x = y := by
    have e (w : H p) := h ⟨w,Z p,Z p,Z p⟩
    have f (w : H p) := h ⟨Z p,w,Z p,Z p⟩
    have g (w : H p) := h ⟨Z p,Z p,w,Z p⟩
    have k (w : H p) := h ⟨Z p,Z p,Z p,w⟩
    simp only [pair,omegaHaarCompletion_pair_zero_left,zero_add,add_zero] at e f g k
    have he := omegaHaarCompletion_pair_ext p _ _ e
    have hf := omegaHaarCompletion_pair_ext p _ _ f
    have hg := omegaHaarCompletion_pair_ext p _ _ g
    have hk := omegaHaarCompletion_pair_ext p _ _ k
    cases x;cases y
    dsimp only at he hf hg hk
    rw [he,hf,hg,hk]

def head (v : C) : H p := r169Frame p (ffLateralOut p c.g.first (s o)) (ffLateralOut p c.g.second (s o)) v.1 v.2

def slot (v : C) := atom p r.c r.z v

def changeBy (v : C) : Ports p :=
    ⟨omegaHaarCompletion_neg p (head c v),slot r (first v),slot r (second v),slot r (rest v)⟩

theorem head_read (v : C) : tape p c (head c v) o = v := by
    simp only [tape,head,r169Frame_pair_right,cl104_gVV,SixArm.xy,SixArm.yx,mul_zero,
        mul_one,zero_add,add_zero]

theorem head_pair (v : C) (y : H p) : B p (head c v) y = dot v (tape p c y o) :=
    r169Frame_pair_left p _ _ y v.1 v.2

theorem slot_read (v : C) (y : H p) :
    B p (slot r v) y = dot v (cell p r.c y r.z) := by
    rw [slot,atom,r169Frame_pair_left]
    unfold cell probe dot
    rw [CSR.add_zero,omegaHaarCompletion_pair_comm _ y,omegaHaarCompletion_pair_comm _ y]

theorem change_pair (v w : C) :
    pair (changeBy c r v) (changeBy c r w) = dot v w + dot v w := by
    dsimp only [pair,changeBy,slot]
    rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,
       head_pair,head_read,slot_pair,slot_pair,slot_pair]
    exact congrArg (fun h => dot v w + h) (split_pair v w)

end CNNA.PaperEUnit.Transport
