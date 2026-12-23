import Unit16AShift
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

def offset (i : Bool) := if i then distance r false else distance r true

inductive History : H p → H p → Prop where
  | start (x : H p) : History x x
  | term {x y : H p} (h : History x y) (i : Bool) (k : TreeN) (a : F) :
      History x (A p y (S p a (past r i (offset r i + k))))

theorem older (x : H p) (i : Bool) (k : TreeN) (a : F) :
    takePair r (A p x (S p a (past r i (s (offset r i + k))))) = takePair r x := by
  have ne (v : TreeN) : s (s (v + k)) ≠ s v := by
    intro he
    have e := TreeN.succ_injective he
    rw [← TreeN.add_succ] at e
    exact TreeN.succ_ne_zero k (TreeN.add_left_cancel (e.trans (TreeN.add_zero v).symm))
  cases i
  · change takePair r (A p x (S p a (X p r.c.g.second (s (s (distance r true + k)))))) = _
    simp only [takePair,first,second,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      cl104_gVVne _ _ _ _ (ne (distance r true)),SixArm.yx,mul_zero,add_zero]
  · change takePair r (A p x (S p a (X p r.c.g.first (s (s (distance r false + k)))))) = _
    simp only [takePair,first,second,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      cl104_gVVne _ _ _ _ (ne (distance r false)),SixArm.xy,mul_zero,add_zero]

theorem propagated (b : C) {x y : H p} (h : History r x y) :
    History r (routeStep r b x) (routeStep r b y) ∧
      takePair r (routeStep r b y) = takePair r (routeStep r b x) := by
  induction h with
  | start => exact ⟨.start _,rfl⟩
  | term h i k a ih =>
    rw [shift_at]
    constructor
    · have he := History.term ih.1 i (s k) a
      rw [TreeN.add_succ] at he
      exact he
    · exact (older r _ i k a).trans ih.2

theorem after_load {x y : H p} (h : History r x y) : History r x (withdraw r y) := by
  let v := takePair r y
  have he : withdraw r y =
      A p (A p y (S p (-v.1) (past r true (offset r true + o))))
        (S p (-v.2) (past r false (offset r false + o))) := by
    rw [TreeN.add_zero,TreeN.add_zero]
    change withdraw r y = A p (A p y (S p (-v.1) (first r))) (S p (-v.2) (second r))
    apply omegaHaarCompletion_pair_ext
    intro w
    rw [omegaHaarCompletion_pair_comm _ w,omegaHaarCompletion_pair_comm _ w,withdraw,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_neg_left,write_test,
      omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,neg_mul,
      neg_mul,add_assoc, ← neg_add,omegaHaarCompletion_pair_comm _ (first r),
      omegaHaarCompletion_pair_comm _ (second r)]
    rfl
  rw [he]
  exact .term (.term h true o (-v.1)) false o (-v.2)

end CNNA.PaperEUnit.Arrival
