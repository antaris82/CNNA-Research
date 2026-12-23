import RemainderGap
import RobustTick
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperETracking
open CNNA.PaperEBarrier CNNA.DotWindowCounting
namespace CNNA.PaperEEmpty
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "q" => CNNA.PaperEPrototype.ideal
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Lt" => TreeN.PathLT
local notation "Y" => CNNA.PaperEActivation.drive
variable {p : N} {c : Site} {g : FFLateralSite} {W : H p → H p}
  {a b k n B h m : TreeN} {K δ : F} {z : TreeZ} {i : Bool}

open CNNA.PaperECalibration CNNA.PaperESweep
def pairMass (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (a b k : TreeN) :=
  stationMass p c g W K m z false a k + stationMass p c g W K m z true b k

variable (g)
theorem mass_at (hc : Captures p c q m W z i a) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (hm : L k m) :
    stationMass p c g W K m z i a k ≤ acc i q k ∧
    acc i q k ≤ stationMass p c g W K m z i a k + 𝟙 := by
  have ht := captured_block g hc (TreeR.le_of_lt ceiling_lt) hk hg hm o
  rw [← stationMass_snapshot p c g W K m z i a k o]
  exact ht

theorem pair_bounds (ha : Captures p c q m W z false a) (hb : Captures p c q m W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hm : L k m) :
    pairMass p c g W K m z a b k ≤ num k ∧ num k ≤ pairMass p c g W K m z a b k+(𝟙+𝟙) := by
  have h₁ := mass_at g ha hk hg hm
  have h₂ := mass_at g hb hk hg hm
  have l := TreeR.add_le_add h₁.1 h₂.1
  have r := TreeR.add_le_add h₁.2 h₂.2
  rw [total_input,ideal_unit,mul_one] at l r
  rw [add_add_add_comm] at r
  exact ⟨l,r⟩

theorem mass_hit {e : F} (ha : Captures p c q m W z false a)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hn : L u k) (hm : L (k+B) m)
    (hc : Covers (K+K) (e+e+(e+e)) B k m) (he : 𝟘 < e) :
    ∃ j, L k j ∧ L j (k+B) ∧ ∀ x : TreeN,
      stationMass p c g W K m z false a k + num x ≤ stationMass p c g W K m z false a j + e →
      stationMass p c g W K m z false a k + num x + (e+e+(e+e)) ≤ stationMass p c g W K m z false a j := by
  have h₀ : 𝟘 ≤ stationMass p c g W K m z false a k :=
    walk_mass_mono p g K (received p c W m z false) (TreeN.zero_le (station a k))
  obtain ⟨j,l,v,hl,hu,hy,hv,hv'⟩ := hc k _ (TreeN.le_refl _) hm h₀
    (mass_at g ha hk hg (TreeN.le_trans (TreeN.le_add k B) hm)).1
  refine ⟨j,hl,hu,?_⟩
  intro x hx
  have hj := TreeN.le_trans hu hm
  have hr := station_barrier g ha hk hg (TreeN.le_trans hn hl) hj
  have ht := station_dose ha hj
  rw [hy] at ht
  have h₁ := TreeR.add_le_add_right e (TreeR.le_of_lt he)
  rw [zero_add] at h₁
  have h₂ := TreeR.add_le_add_right (e+e) (TreeR.le_of_lt (CNNA.Elastic.sum_pos he he))
  rw [zero_add] at h₂
  exact TreeR.le_trans (TreeR.add_le_add_left _ hv) (offset_push hk hr.1 hr.2 ht hv'
    (TreeR.le_trans h₁ (TreeR.le_trans h₂ hv)) hx)

end CNNA.PaperEEmpty
