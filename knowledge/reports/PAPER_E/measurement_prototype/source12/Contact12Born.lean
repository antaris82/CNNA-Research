import Contact12Train
import Rot12Gap
import Long11Ratio

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource
open CNNA.PaperFOutletLimit CNNA.PaperETrain
open CNNA.SixArm (inlet tape Site)
namespace CNNA.PaperETrigger
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "S" => r179ComplexScale
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)

theorem born_source (hk : 𝟙 < K) (w : TreeN → TreeN) (hw : LongWindow w) :
    ∃ J, ∀ j, L J j → ∀ n,
      let q := launch p w j
      unpack c g (archive m g K q n) n o = program p q n ∧
      (∀ h k a, L (s k+a) h → (light m g K q n h k a = 𝟙 ↔ lt k n)) ∧
      (∀ k, lt k n → pulse m q n k = recover p (journey p q k)) := by
  have hh := TreeR.converges_mul (omegaRealConverges_constant K) (cap_limit (launch_limit p w hw))
  rw [ideal_unit,mul_one] at hh
  obtain ⟨J,hJ⟩ := CNNA.PaperELag.Long.eventualSide (omegaRealConverges_constant 𝟙) hh hk
  refine ⟨J,fun j hj n => ⟨contents m g K _ n (hJ j hj),?_,?_⟩⟩
  · exact fun h k a ha => signal_iff m g K _ n (hJ j hj) ha
  intro k h
  rw [emitted m _ h,read_journey]

theorem exhaustion (n : TreeN) :
    pulse m ideal n n = S (𝟙 + cl104A m.b) (turn ideal n) ∧
    light m g 𝟙 ideal n (s n) n o = 𝟘 ∧
    forward p c g (history m g 𝟙 ideal n (s n) (s n)) o = (𝟘,𝟘) ∧
    dump p c g (history m g 𝟙 ideal n (s n) (s n)) o = pulse m ideal n n := by
  have ht : L (s n + o) (s n) := by rw [TreeN.add_zero]; exact TreeN.le_refl _
  refine ⟨after_supply m ideal n,(quiet m g 𝟙 ideal n ht (TreeN.le_refl _)).2,?_⟩
  rcases split_rows m g 𝟙 ideal n unit_gain ht with he|he
  · exact False.elim (TreeN.lt_irrefl _ he.1)
  rw [TreeN.add_zero] at he
  exact he.2

def single (x : H p) := contact p g K (sense p c x) (V p g)

theorem no_joint_isometry :
    let x := start m ideal u
    let z := start m ideal o
    let v := single (c:=c) g 𝟙
    B p (step m z) (step m x) + B p (v z) (v x) ≠ B p z x + B p (V p g) (V p g) := by
  have hv : 𝟙 ≤ 𝟙*sense p c (start m ideal u) := by
    have hh := driven m ideal u (TreeN.zero_lt_succ o)
    change sense p c (start m ideal u) = _ at hh
    rw [hh]
    exact unit_gain
  have hz : 𝟙*sense p c (start m ideal o) ≤ 𝟘 := by
    have hh := spent m ideal o (TreeN.le_refl o)
    change sense p c (start m ideal o) = _ at hh
    rw [hh,mul_zero]
    exact TreeR.le_refl _
  obtain ⟨he,h⟩ := cross_defect g (sense p c) 𝟙 p _ _ hv hz
  dsimp only [single]
  rw [step_pair,h,he]
  intro eq
  have h0 := add_left_cancel eq
  have hp := CNNA.Elastic.sum_pos (TreeR.zero_lt_one (K:=QStar)) TreeR.zero_lt_one
  rw [← h0] at hp
  exact TreeR.lt_irrefl _ hp

end CNNA.PaperETrigger
