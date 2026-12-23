import Unit16ARead
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.PaperERadar
namespace CNNA.PaperEUnit.Arrival

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "J" => c109Half
local notation "X" => ffLateralOut
local notation "readAt" => CNNA.PaperECapture.read
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p) (g : FFLateralSite)

structure Ports (p : N) where
  src : H p
  l : H p
  r : H p

variable (x y z : Ports p)

def pair : F := B p x.src y.src + J*(B p x.l y.l + B p x.r y.r)

def plusR : Ports p := ⟨A p x.src y.src,A p x.l y.l,A p x.r y.r⟩

def scaleR (h : F) : Ports p := ⟨S p h x.src,S p h x.l,S p h x.r⟩

theorem pair_comm : pair x y = pair y x := by
  unfold pair
  rw [omegaHaarCompletion_pair_comm _ x.src,omegaHaarCompletion_pair_comm _ x.l,
    omegaHaarCompletion_pair_comm _ x.r]

theorem pair_plus : pair (plusR x y) z = pair x z + pair y z := by
  dsimp only [pair,plusR]
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_left,add_add_add_comm (B p x.l _), left_distrib, add_add_add_comm]

theorem pair_scale (h : F) : pair (scaleR x h) y = h*pair x y := by
  dsimp only [pair,scaleR]
  simp only [omegaHaarCompletion_pair_scale_left,left_distrib]
  rw [mul_left_comm J h,mul_left_comm J h]

theorem half_cancel {a b : F} (h : J*a = J*b) : a = b := by
  have he := congr (congrArg (fun x : F => (x + ·)) h) h
  change J*a + J*a = J*b + J*b at he
  rwa [← right_distrib,← right_distrib,c109_half_double,one_mul,one_mul] at he

theorem separate (h : ∀ w, pair w x = pair w y) : x = y := by
  have e (w : H p) := h ⟨w,Z p,Z p⟩
  have f (w : H p) := h ⟨Z p,w,Z p⟩
  have k (w : H p) := h ⟨Z p,Z p,w⟩
  simp only [pair,omegaHaarCompletion_pair_zero_left,zero_add,add_zero,mul_zero] at e f k
  have he := omegaHaarCompletion_pair_ext p _ _ e
  have hf := omegaHaarCompletion_pair_ext p _ _ (fun w => half_cancel (f w))
  have hk := omegaHaarCompletion_pair_ext p _ _ (fun w => half_cancel (k w))
  cases x;cases y
  dsimp only at he hf hk
  rw [he,hf,hk]

def takeReady : C := (J*B p (R p g) x.l,J*B p (R p g) x.r)

def changeBy (v : C) : Ports p :=
  ⟨omegaHaarCompletion_neg p (write r v),S p v.1 (R p g),S p v.2 (R p g)⟩

theorem ready_read (v : C) : takeReady g (changeBy r g v) = v := by
  dsimp only [changeBy,takeReady]
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,ready_norm,
    mul_left_comm J v.1,mul_left_comm J v.2,left_distrib,mul_one,c109_half_double,
    mul_one,mul_one]

theorem test_change (v : C) : pair (changeBy r g v) x =
    -dot v (takePair r x.src) + dot v (takeReady g x) := by
  dsimp only [pair,changeBy,dot,takeReady]
  rw [omegaHaarCompletion_pair_neg_left,write_test,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,left_distrib,
    mul_left_comm J,mul_left_comm J v.2]
  rfl

theorem change_pair (v w : C) :
    pair (changeBy r g v) (changeBy r g w) = dot v w + dot v w := by
  have ht := test_change r g (changeBy r g w) v
  rw [ready_read] at ht
  dsimp only [changeBy,takePair] at ht
  have he := read_write r w
  rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_left,
    show B p (write r w) (first r) = w.1 from congrArg Prod.fst he,
    show B p (write r w) (second r) = w.2 from congrArg Prod.snd he] at ht
  dsimp only [dot] at ht
  rwa [mul_neg,mul_neg,← neg_add,neg_neg] at ht

end CNNA.PaperEUnit.Arrival
