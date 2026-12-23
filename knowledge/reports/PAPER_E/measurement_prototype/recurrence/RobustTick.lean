import CapturedGrowth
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

def stationMass (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (i : Bool) (a k : TreeN) :=
  mass p g (walk p g P K (received p c W m z i) (station a k))

def RobustArm (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (i : Bool) (a k : TreeN) (ε : F) :=
  ∀ l, L (station a (s k)) l → ∀ t, L (station a k) t → Lt t (station a (s k)) →
    lamp p g (atRound p c g W K (launchAt p c q m z) l i t) < 𝟙 + -ε

def RobustBlock (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (a b k : TreeN) (ε : F) :=
  RobustArm p c g W K m z false a k ε ∧ RobustArm p c g W K m z true b k ε

theorem walk_mass_mono (p : N) (g : FFLateralSite) (K : F) (y : TreeN → F)
    {j l : TreeN} (hj : L j l) :
    mass p g (walk p g P K y j) ≤ mass p g (walk p g P K y l) := by
  obtain ⟨r,rfl⟩ := TreeN.exists_of_le hj
  induction r with
  | nil => rw [show ([] : TreeN) = o from rfl,TreeN.add_zero]; exact TreeR.le_refl _
  | cons d r ih =>
    cases d
    change mass p g (walk p g P K y j) ≤ mass p g (walk p g P K y (j+s r))
    rw [TreeN.add_succ,fresh_mass]
    have h := TreeR.add_le_add (show 𝟘 ≤ lamp p g (CNNA.PaperEActivation.output p g P K y (j+r))
      from omegaHaarCompletion_energy_nonneg p _) (ih (TreeN.le_add j r))
    rwa [zero_add] at h

theorem stationMass_mono (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (i : Bool) (a : TreeN) {j l : TreeN} (hj : L j l) :
    stationMass p c g W K m z i a j ≤ stationMass p c g W K m z i a l :=
  walk_mass_mono p g K _ (station_mono a hj)

theorem stationMass_snapshot (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (K : F) (m : TreeN) (z : TreeZ) (i : Bool) (a k r : TreeN) :
    mass p g ((CNNA.PaperETracking.snapshot p c g W K q m z (station a k) r).used i) =
      stationMass p c g W K m z i a k := by
  rw [CNNA.PaperETracking.snapshot,realization]
  rfl

theorem lamp_increment (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (K : F) (m : TreeN) (z : TreeZ) (i : Bool) (a k l t : TreeN)
    (hs : L (station a (s k)) l) (ht : L (station a k) t) (hu : Lt t (station a (s k))) :
    lamp p g (atRound p c g W K (launchAt p c q m z) l i t) +
      stationMass p c g W K m z i a k ≤ stationMass p c g W K m z i a (s k) := by
  let y := received p c W m z i
  have hh := walk_mass_mono p g K y (TreeN.succ_le_of_lt hu)
  rw [fresh_mass] at hh
  rw [CNNA.PaperEActivation.front p c g W K _ i (TreeN.le_trans (TreeN.succ_le_of_lt hu) hs)]
  exact TreeR.le_trans (TreeR.add_le_add_left _ (walk_mass_mono p g K y ht)) hh

theorem arm_test (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (i : Bool) (a k : TreeN) {ε : F} (he : 𝟘 < ε) :
    RobustArm p c g W K m z i a k ε ∨
    stationMass p c g W K m z i a k + 𝟙 ≤ stationMass p c g W K m z i a (s k) + (ε+ε) := by
  let x := stationMass p c g W K m z i a k
  let y := stationMass p c g W K m z i a (s k)
  have hh := TreeR.add_lt_add_right (y+ε) he
  rw [zero_add,add_comm ε,add_assoc y] at hh
  rcases TreeR.lt_cotrans (x+𝟙) hh with h|h
  · left
    intro l hl t ht hu
    have hc := TreeR.lt_of_le_of_lt
      (TreeR.add_le_add_right ε (lamp_increment p c g W K m z i a k l t hl ht hu)) h
    change lamp p g (atRound p c g W K (launchAt p c q m z) l i t) + x + ε < x+𝟙 at hc
    have hr := TreeR.add_lt_add_right (-x) hc
    rw [add_right_comm _ ε (-x),add_assoc _ x (-x),add_neg_cancel,add_zero,
      add_right_comm x 𝟙 (-x),add_neg_cancel,zero_add] at hr
    have hl' := TreeR.add_lt_add_right (-ε) hr
    rwa [add_assoc,add_neg_cancel,add_zero] at hl'
  · exact .inr (TreeR.le_of_lt h)

theorem robust_tick (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (a b k : TreeN) {ε : F} (he : 𝟘 < ε) :
    RobustBlock p c g W K m z a b k ε ∨
    (stationMass p c g W K m z false a k + 𝟙 ≤ stationMass p c g W K m z false a (s k) + (ε+ε) ∧
     stationMass p c g W K m z true b k ≤ stationMass p c g W K m z true b (s k)) ∨
    (stationMass p c g W K m z false a k ≤ stationMass p c g W K m z false a (s k) ∧
     stationMass p c g W K m z true b k + 𝟙 ≤ stationMass p c g W K m z true b (s k) + (ε+ε)) := by
  rcases arm_test p c g W K m z false a k he with h|h
  · rcases arm_test p c g W K m z true b k he with hh|hh
    · exact .inl ⟨h,hh⟩
    · exact .inr (.inr ⟨stationMass_mono p c g W K m z false a (TreeN.le_succ k),hh⟩)
  · exact .inr (.inl ⟨h,stationMass_mono p c g W K m z true b (TreeN.le_succ k)⟩)

end CNNA.PaperEEmpty
