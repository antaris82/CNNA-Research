import Phase3_0271.ActiveTape
import Phase3_0271.CoupledWriter
import Phase3_0271.TrainLag
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow
namespace CNNA.PaperEActivation
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Roll" => ffDRPPhaseReleaseRound
local notation "num" => (TreeR.natR : TreeN → F)
local notation "L" => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.IntrinsicCounter CNNA.PaperFOutletLimit CNNA.PaperETrain
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u

def price : F := G+G

theorem price_pos : 𝟘 < price := CNNA.Elastic.sum_pos site_gain.2 site_gain.2

theorem nonneg (a : TreeN) : 𝟘 ≤ num a :=
  (TreeR.natR_le_iff o a).1 (TreeN.zero_le a)

def Spaced (q : C) (K : F) (n : TreeN) :=
  𝟘 ≤ K ∧ ∀ k, L k n → ∀ i e,
    LocalGate.Spec price (price * crossing q i e k) (book i e k).1
      (price * balance q i e k) ∧ 𝟙 ≤ K*(price * balance q i e k)

theorem enough {x : F} (h : 𝟘 < x) : ∃ a : TreeN, 𝟙 < num a * x := by
  obtain ⟨y,hy⟩ := TreeR.exists_inv_of_apart (x := x) (Or.inr h)
  obtain ⟨a,ha⟩ := TreeR.archimedean y
  have he := TreeR.mul_lt_mul_of_pos_left h ha
  rw [hy,mul_comm] at he
  exact ⟨a,he⟩

private theorem one_contact {z : TreeN → C} (h : tends z ideal) (i e : Bool) (k : TreeN) :
    ∃ a, ∀ b j, L a b → L a j → 𝟙 ≤ num b * (price * balance (z j) i e k) := by
  have hp := TreeR.mul_pos price_pos (contact_interior apparatus.out i e k).1
  obtain ⟨a,ha⟩ := enough hp
  have hz := TreeR.converges_mul (omegaRealConverges_constant price) (balance_limit h i e k)
  obtain ⟨c,hc⟩ := positive_eventually hz hp
  have ht := TreeR.converges_add (TreeR.converges_mul (omegaRealConverges_constant (num a)) hz)
    (omegaRealConverges_constant (-𝟙))
  have hd := TreeR.add_lt_add_right (-𝟙) ha
  rw [add_neg_cancel] at hd
  obtain ⟨d,hd⟩ := positive_eventually ht hd
  refine ⟨TreeN.maxN a (TreeN.maxN c d),fun b j hb hj => ?_⟩
  have hj' := TreeN.le_trans (TreeN.le_maxN_right _ _) hj
  have hpos := hc j (TreeN.le_trans (TreeN.le_maxN_left _ _) hj')
  have hl := TreeR.add_lt_add_right 𝟙 (hd j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj'))
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hl
  have hu : num a ≤ num b := (TreeR.natR_le_iff a b).1
    (TreeN.le_trans (TreeN.le_maxN_left _ _) hb)
  have he := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos) hu
  rw [mul_comm _ (num a),mul_comm _ (num b)] at he
  exact TreeR.le_trans (TreeR.le_of_lt hl) he

theorem uniform_gain {z : TreeN → C} (h : tends z ideal) (n : TreeN) :
    ∃ a, ∀ b j, L a b → L a j → Spaced (z j) (num b) n := by
  let f := fun (i e : Bool) (k K : TreeN) => ∀ b j, L K b → L K j →
    𝟙 ≤ num b * (price * balance (z j) i e k)
  obtain ⟨a,ha⟩ := common_precision f
    (fun _ _ _ _ _ hl hw b j hb hj => hw b j (TreeN.le_trans hl hb) (TreeN.le_trans hl hj))
    (one_contact h) n
  let t := fun (i e : Bool) (k K : TreeN) => ∀ j, L K j →
    LocalGate.Spec 𝟙 (crossing (z j) i e k) (book i e k).1 (balance (z j) i e k)
  obtain ⟨c,hc⟩ := common_precision t
    (fun _ _ _ _ _ hl hw j hj => hw j (TreeN.le_trans hl hj)) (unit_cell h) n
  refine ⟨TreeN.maxN a c,fun b j hb hj => ⟨nonneg b,fun k hk i e => ⟨?_,
    ha k hk i e b j (TreeN.le_trans (TreeN.le_maxN_left _ _) hb)
      (TreeN.le_trans (TreeN.le_maxN_left _ _) hj)⟩⟩⟩
  have hh := CNNA.PaperEScreen.scaled_gate (hc k hk i e j (TreeN.le_trans (TreeN.le_maxN_right _ _) hj))
  rwa [mul_one] at hh

theorem finite_gain (n : TreeN) :
    ∃ a, ∀ b, L a b → Spaced ideal (num b) n := by
  have ht : tends (fun _ => ideal) ideal :=
    ⟨omegaRealConverges_constant _,omegaRealConverges_constant _⟩
  obtain ⟨a,ha⟩ := uniform_gain ht n
  exact ⟨a,fun b hb => ha b a hb (TreeN.le_refl _)⟩

end CNNA.PaperEActivation
