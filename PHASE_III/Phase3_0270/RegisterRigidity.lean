import Phase3_0270.Rigidity
import Phase3_0270.SingleArm
import Phase3_0270.PortScale

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
local notation "decode" => SingleArm.calibrate

def rowSum (p : N) (q : C) (i : Bool) (t : TreeN → TreeN) : TreeN → F
  | [] => 𝟘
  | _::n => rowSum p q i t n + SingleArm.row p q i n (t n)

theorem accumulated (p : N) (q : C) (i : Bool) (t : TreeN → TreeN) (n : TreeN) :
    rowSum p q i t n = acc i q n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    rw [rowSum,ih,SingleArm.row_eq]
    rfl

def NamedPrice (p : N) (q : C) (i : Bool) (t : TreeN → TreeN) (T : F) (A : TreeN → TreeN) :=
  ∀ n, Cell T (rowSum p q i t n) (A n)

private theorem unpack {p : N} {i : Bool} {t A : TreeN → TreeN} {r T : F}
    (hr : 𝟘 < r*r) (hp : 𝟘<T) (h : NamedPrice p (portScale r ideal) i t T A) :
    ∃ a : F, 𝟘 < a ∧ r*r*a = T ∧ Priced i a A := by
  obtain ⟨v,hv⟩ := TreeR.exists_inv_of_apart (Or.inr hr : RApart (r*r) 𝟘)
  have he : r*r*(v*T) = T := by rw [← mul_assoc,hv,one_mul]
  have hpos : 𝟘<v*T := c109_pos_of_mul_pos hr (by rw [mul_comm,he]; exact hp)
  refine ⟨_,hpos,he,fun n => ?_⟩
  have hc := h n
  rw [accumulated,acc_scale] at hc
  have hh (k : TreeN) : v*(num k*T) = num k*(v*T) := mul_left_comm _ _ _
  have g : 𝟘<v := c109_pos_of_mul_pos hr (by rw [mul_comm,hv]; exact TreeR.zero_lt_one)
  have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt g) hc.1
  have hu := TreeR.mul_lt_mul_of_pos_left g hc.2
  rw [hh,← mul_assoc v (r*r),mul_comm v (r*r),hv,one_mul] at hl hu
  exact ⟨hl,hu⟩

theorem register_rigidity {p : N} {A B ta tb : TreeN → TreeN} {r X Y : F}
    (hr : 𝟘 < r*r) (hx : 𝟘<X) (hy : 𝟘<Y)
    (h : NamedPrice p (portScale r ideal) false ta X A)
    (g : NamedPrice p (portScale r ideal) true tb Y B) (k l : TreeN) :
    (∃ n, Tail A B n) ↔
      X = decode (SingleArm.window p (portScale r ideal) false ta k) ∧
      Y = decode (SingleArm.window p (portScale r ideal) true tb l) := by
  obtain ⟨a,ha,he,hm⟩ := unpack hr hx h
  obtain ⟨b,hb,hf,hn⟩ := unpack hr hy g
  rw [threshold_rigidity ha hb hm hn,SingleArm.calibrated,SingleArm.calibrated,
    capacity_scale,ideal_unit,← he,← hf]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · intro hh
    exact ⟨TreeR.mul_left_cancel_of_apart (Or.inr hr) hh.1,
      TreeR.mul_left_cancel_of_apart (Or.inr hr) hh.2⟩

end CNNA.PaperECalibration
