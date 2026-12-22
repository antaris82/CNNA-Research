import Rigidity
import Thinning
import Settlement
import RestartTest
import GainTest
import MinimalArm
import Noise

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


open CNNA.PaperEContact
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

theorem local_contact_laws (p : N) (i e : Bool) (k m t : TreeN) (h : TreeN → TreeN) :
    let T := (G+G)*decode (SingleArm.window p ideal i h t)
    let W := cash p ideal i e k
    (Repeatable T W m ↔ m=(book i e k).1) ∧
    (Envelope T (sweep p ideal i e k) m ↔ m=(book i e k).1) := by
  dsimp only
  rw [SingleArm.calibrated,contact_output,ideal_unit,mul_one]
  exact ⟨Iff.rfl,sweep_output p i e k m⟩

theorem finite_package (p : N) (w : TreeN → TreeN) (hw : LongWindow w) (n : TreeN) :
    ∃ K, ∀ j, L K j →
      let q := launch p w j
      Instrument p q n ∧ ContactCells q (firstScale q) n ∧
      Alternatives p q false (s TreeN.two) ∧
      (∀ k, L k n → Forced q k) ∧
      (∀ k, L k (s n) → ∀ i e m,
        Repeatable ((G+G)*firstScale q i) (cash p q i e k) m → m = (book i e k).1) ∧
      ∀ i hold k, L k (s n) → ∀ e l,
        SingleArm.Detected (SingleArm.iterate (SingleArm.init (SingleArm.window p q i hold o)
          (SingleArm.markerRead p q o)) k) e l ↔ GateLedger.selected (feed i) k e l = true := by
  obtain ⟨a,ha⟩ := separate_local p w hw n
  obtain ⟨b,hb⟩ := born_alternatives p w hw
  obtain ⟨c,hc⟩ := finite_forced p w hw n
  obtain ⟨d,hd⟩ := local_born_output p w hw n
  obtain ⟨f,hf⟩ := SingleArm.finite_protocol p w hw n
  refine ⟨TreeN.maxN (TreeN.maxN a b) (TreeN.maxN c (TreeN.maxN d f)),fun j hj => ?_⟩
  have split {r t : TreeN} (h : L (TreeN.maxN r t) j) : L r j ∧ L t j :=
    ⟨TreeN.le_trans (TreeN.le_maxN_left _ _) h,TreeN.le_trans (TreeN.le_maxN_right _ _) h⟩
  obtain ⟨h₁,h₂⟩ := split hj
  obtain ⟨h₃,h₄⟩ := split h₂
  exact ⟨(ha j (split h₁).1).1,(ha j (split h₁).1).2,hb j (split h₁).2,hc j h₃,
    hd j (split h₄).1,(hf j (split h₄).2).2⟩

end CNNA.PaperECalibration
