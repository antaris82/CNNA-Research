import Phase3_0270.RegisterRigidity
import Phase3_0270.Thinning
import Phase3_0270.Settlement
import Phase3_0270.RestartTest
import Phase3_0270.GainTest
import Phase3_0270.MinimalArm
import Phase3_0270.Noise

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
