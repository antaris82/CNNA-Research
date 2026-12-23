import DriveWindow
import Subcritical

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
namespace CNNA.PaperETracking

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}

def snapshot (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (K : F) (q : C) (n : TreeN) (z : TreeZ) (t r : TreeN) :=
  travel (step p c g W K) (start p g (launchAt p c q n z) (t+r)) t

theorem captured_tracking (hc : Captures p c q n W z i a) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (t r : TreeN) :
    let v := snapshot p c g W K q n z t r
    let m := mass p g (v.used i)
    let y := bank p c i v.wire o t
    m*P ≤ y ∧ y ≤ m*P + P := by
  obtain ⟨hz,hi⟩ := drive_window hc
  have ht := bench_tracking p c g W hk hg (launchAt p c q n z) i
    (by rw [hz]; exact TreeR.le_refl _) (by rw [hz]; exact TreeR.le_of_lt price_pos)
    (fun j => (hi j).1) (fun j => TreeR.le_trans (hi j).2 (TreeR.add_le_add_left _ hq)) t r
  unfold snapshot
  rw [realization]
  rw [realization] at ht
  exact ht

theorem captured_gap (hc : Captures p c q n W z i a) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hu : K*ceiling q < 𝟙) (t r : TreeN) :
    let v := snapshot p c g W K q n z t r
    ∀ x ∈ v.used i, lamp p g x + gap (K*ceiling q) ≤ 𝟙 ∧ lamp p g x < 𝟙 := by
  obtain ⟨hz,hi⟩ := drive_window hc
  unfold snapshot
  rw [realization]
  intro v x hx
  have ht := tape_gap p g _ hk hg (ceiling_nonneg q) hq (TreeR.le_of_lt hu) hz hi t x hx
  exact ⟨ht,gap_excludes p g hu ht⟩

private theorem scale_cancel {x y : F} (h : x*P ≤ y*P) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hl
  have ht := TreeR.mul_lt_mul_of_pos_left price_pos hl
  rw [mul_comm P y,mul_comm P x] at ht
  exact TreeR.not_lt_of_le h ht

theorem captured_block (hc : Captures p c q n W z i a) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) {k : TreeN} (hl : L k n) (r : TreeN) :
    let m := mass p g ((snapshot p c g W K q n z (tick k+a) r).used i)
    m ≤ acc i q k ∧ acc i q k ≤ m+𝟙 := by
  have h := captured_tracking g hc hq hk hg (tick k+a) r
  simp only [snapshot,realization,built,current_bank hc,CNNA.PaperETrain.delay,
    settled p q hl] at h ⊢
  let v := walk p g P K (Y p c W (launchAt p c q n z) i) (tick k+a)
  change mass p g v * P ≤ P * acc i q k ∧ P * acc i q k ≤ mass p g v * P + P at h
  rw [mul_comm P (acc i q k)] at h
  refine ⟨scale_cancel h.1,scale_cancel ?_⟩
  rw [right_distrib,one_mul]
  exact h.2

theorem captured_final (hc : Captures p c q n W z i a) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) {t : TreeN} (ht : L (tick n + a) t) (r : TreeN) :
    let m := mass p g ((snapshot p c g W K q n z t r).used i)
    m ≤ acc i q n ∧ acc i q n ≤ m+𝟙 := by
  have h := captured_tracking g hc hq hk hg t r
  simp only [snapshot,realization,built,final_bank hc ht,settled p q (TreeN.le_refl n)] at h ⊢
  let v := walk p g P K (Y p c W (launchAt p c q n z) i) t
  change mass p g v * P ≤ P * acc i q n ∧ P * acc i q n ≤ mass p g v * P + P at h
  rw [mul_comm P (acc i q n)] at h
  refine ⟨scale_cancel h.1,scale_cancel ?_⟩
  rw [right_distrib,one_mul]
  exact h.2

def Outcome (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (K : F) (q : C) (n : TreeN) (z : TreeZ) (a b : TreeN) : Prop :=
  ∀ t r : TreeN,
    let v := snapshot p c g W K q n z t r
    let m := mass p g (v.used false) + mass p g (v.used true)
    (L (tick n+a) t → L (tick n+b) t →
      m ≤ num n*capacity q ∧ num n*capacity q ≤ m+(𝟙+𝟙)) ∧
    (∀ i, mass p g (v.used i)*P ≤ bank p c i v.wire o t ∧
      bank p c i v.wire o t ≤ mass p g (v.used i)*P + P) ∧
    (K*ceiling q < 𝟙 →
      ∀ i, ∀ x ∈ v.used i, lamp p g x + gap (K*ceiling q) ≤ 𝟙 ∧ lamp p g x < 𝟙)

theorem outcome (hA : Captures p c q n W z false a) (hB : Captures p c q n W z true b)
    (hq : ceiling q ≤ P) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    Outcome p c g W K q n z a b := by
  intro t r
  refine ⟨fun ha hb => ?_,fun i => ?_,fun hu i => ?_⟩
  · obtain ⟨h₁,h₂⟩ := captured_final g hA hq hk hg ha r
    obtain ⟨h₃,h₄⟩ := captured_final g hB hq hk hg hb r
    rw [← total_input q n]
    refine ⟨TreeR.add_le_add h₁ h₃,?_⟩
    have hh := TreeR.add_le_add h₂ h₄
    rw [add_add_add_comm] at hh
    exact hh
  · cases i
    · exact captured_tracking g hA hq hk hg t r
    · exact captured_tracking g hB hq hk hg t r
  · cases i
    · exact captured_gap g hA hq hk hg hu t r
    · exact captured_gap g hB hq hk hg hu t r

def Settings (p : N) (c : Site) (g : FFLateralSite) (T : H p → H p) (K : F) (q : C) :=
  ∀ n m d : TreeN,
    let r := m+d
    let V := recordStep p c T (Z r) (-Z r)
    Outcome p c g V K q n 𝟘 r r ∧ Outcome p c g V K q n (-Z d) m (r+d)

theorem settings (hh : Native p c U U T R) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) : Settings p c g T K q := by
  intro n m d
  obtain ⟨ha,hb,hc,hd⟩ := capture_switch hh q n m d
  exact ⟨outcome g ha hb hq hk hg,outcome g hc hd hq hk hg⟩

theorem ideal_settings (hh : Native p c U U T R) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    Settings p c g T K ideal := settings g hh (TreeR.le_of_lt ceiling_lt) hk hg

theorem refined_settings (hh : Native p c U U T R) (w : TreeN → TreeN) (hw : LongWindow w) :
    ∃ j, ∀ k, L j k → ∀ A : F, 𝟘 ≤ A → 𝟙 ≤ A*P → Settings p c g T A (launch p w k) := by
  obtain ⟨j,hj⟩ := below_eventually (ceiling_limit (launch_limit p w hw)) ceiling_lt
  exact ⟨j,fun k h A hk hg => settings g hh (TreeR.le_of_lt (hj k h)) hk hg⟩

theorem refined_gap (w : TreeN → TreeN) (hw : LongWindow w) (h : K*P*ofQ lateQ < 𝟙) :
    ∃ j, ∀ k, L j k → K*ceiling (launch p w k) < 𝟙 := by
  have hc := TreeR.converges_mul (omegaRealConverges_constant K)
    (ceiling_limit (launch_limit p w hw))
  rw [ceiling_ideal,← mul_assoc] at hc
  exact below_eventually hc h

end CNNA.PaperETracking
