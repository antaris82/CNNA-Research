import GainBridge
import LagCesaro
import Band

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
open CNNA.PaperEPrototype.ReturnStep
local notation "Σt" => CNNA.PaperELag.total
local notation "μ" => CNNA.PaperELag.average
local notation "h2" => c109Half

private theorem prefix_stock_same (p : N) (q : C) (i : Bool)
    {k n t : TreeN} (h : L k n) (ht : L t (tick k)) : stock p q n t i = stock p q k t i := by
  obtain ⟨j,hj⟩ := four_cases t
  rcases TreeN.le_or_lt k j with ha|hb
  · have hs : L (tick j) t := by
      rcases hj with e|e|e|e
      · rw [e]; exact TreeN.le_refl _
      · rw [e]; exact TreeN.le_succ _
      · rw [e]; exact TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _)
      · rw [e]; exact TreeN.le_trans (TreeN.le_succ _) (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))
    rw [TreeN.le_antisymm ht (TreeN.le_trans (tick_mono ha) hs),
      settled p q h,settled p q (TreeN.le_refl k)]
  · have hl := TreeN.succ_le_of_lt hb
    have hu := TreeN.le_trans hl h
    obtain ⟨e₁,e₂,e₃,_⟩ := substeps p q hu i
    obtain ⟨d₁,d₂,d₃,_⟩ := substeps p q hl i
    have he := TreeN.le_trans (TreeN.le_succ j) hl
    have e := (settled p q (TreeN.le_trans he h) i).trans (settled p q he i).symm
    rcases hj with h'|h'|h'|h'
    · rw [h']; exact e
    · rw [h']; exact e₁.trans (e.trans d₁.symm)
    · rw [h']; exact e₂.trans (e.trans d₂.symm)
    · rw [h']; exact e₃.trans d₃.symm

def prefixMass (p : N) (g : FFLateralSite) (K : F) (q : C) (i : Bool) (k : TreeN) :=
  mass p g (walk p g P K (fun t => stock p q k t i) (tick k))

private theorem aligned (hk : 𝟘 ≤ K) {k : TreeN} (hl : L k n) (t : TreeN) (ht : L t (tick k)) :
    mass p g (walk p g P K (integrate p q n i a) (t+a)) =
      mass p g (walk p g P K (fun u => stock p q k u i) t) := by
  induction t with
  | nil => exact (startup hk (q:=q) (p:=p) (n:=n) (i:=i) (a:=a) rfl g a (TreeN.le_refl _)).2.1
  | cons d t ih =>
    cases d
    change mass p g (walk p g P K (integrate p q n i a) (s t+a)) =
      mass p g (walk p g P K (fun u => stock p q k u i) (s t))
    rw [TreeN.succ_add,mass_step,mass_step,ih (TreeN.le_trans (TreeN.le_succ t) ht),
        ← TreeN.succ_add,CNNA.PaperETrain.delay,prefix_stock_same p q i (t:=s t) hl ht]

theorem retarded_output (hc : Captures p c q n W z i a) (hk : 𝟘 ≤ K)
    {k t l : TreeN} (hl : L k n) (ht : L (s t) (tick k)) (hs : L (s (t+a)) l) :
    atRound p c g W K (launchAt p c q n z) l i (t+a) =
      output p g P K (fun u => stock p q k u i) t := by
  have he : Y p c W (launchAt p c q n z) i = integrate p q n i a :=
    funext (current_bank hc)
  rw [CNNA.PaperEActivation.front p c g W K _ i hs,he,CNNA.PaperEActivation.output,CNNA.PaperEActivation.output,
    ← TreeN.succ_add,CNNA.PaperETrain.delay,prefix_stock_same p q i hl ht,
    CNNA.PaperEActivation.fresh,CNNA.PaperEActivation.fresh,
    aligned g hk hl t (TreeN.le_trans (TreeN.le_succ t) ht)]

theorem snapshot_mass (hc : Captures p c q n W z i a) (hk : 𝟘 ≤ K)
    {k : TreeN} (hl : L k n) (r : TreeN) :
    mass p g ((snapshot p c g W K q n z (tick k+a) r).used i) = prefixMass p g K q i k := by
  have he : Y p c W (launchAt p c q n z) i = integrate p q n i a :=
    funext (current_bank hc)
  rw [snapshot,realization,built]
  dsimp only
  rw [he]
  exact aligned g hk hl (tick k) (TreeN.le_refl _)

theorem prefix_tracking (hh : Native p c U U T R) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (i : Bool) (k : TreeN) :
    prefixMass p g K q i k ≤ acc i q k ∧ acc i q k ≤ prefixMass p g K q i k+𝟙 := by
  obtain ⟨ha,hb,_⟩ := capture_switch hh q k o o
  have hc : Captures p c q k (recordStep p c T (Z (o+o)) (-Z (o+o))) 𝟘 i (o+o) := by
    cases i
    · exact ha
    · exact hb
  rw [← snapshot_mass g hc hk (TreeN.le_refl k) o]
  exact captured_block g hc hq hk hg (TreeN.le_refl k) o

def perBlock (p : N) (g : FFLateralSite) (K : F) (q : C) (i : Bool) (k : TreeN) :=
  prefixMass p g K q i (s k) + -prefixMass p g K q i k

theorem prefix_sum (p : N) (K : F) (q : C) (i : Bool) (n : TreeN) :
    Σt (perBlock p g K q i) n = prefixMass p g K q i n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change Σt _ n + perBlock p g K q i n = _
    rw [ih,perBlock,add_left_comm,add_neg_cancel,add_zero]
    rfl

theorem actual_sum (hc : Captures p c q n W z i a) (hk : 𝟘 ≤ K)
    {k : TreeN} (hl : L k n) (r : TreeN) :
    Σt (perBlock p g K q i) k =
      mass p g ((snapshot p c g W K q n z (tick k+a) r).used i) := by
  rw [prefix_sum,snapshot_mass g hc hk hl r]

theorem arm_deviation (hh : Native p c U U T R) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (i : Bool) (k : TreeN) :
    Tiny (prefixMass p g K q i k + -(num k*(h2*capacity q)))
      (𝟙+(reciprocal*capacity q+reciprocal*capacity q)) := by
  obtain ⟨hl,hu⟩ := prefix_tracking g hh hq hk hg i k
  let m := prefixMass p g K q i k
  have ha : Tiny (m+ -acc i q k) 𝟙 := by
    have h₁ := TreeR.add_le_add_right (-acc i q k) hl
    have h₂ := TreeR.add_le_add_right (-acc i q k) hu
    rw [add_neg_cancel] at h₁
    rw [add_neg_cancel,add_right_comm] at h₂
    have h₃ := TreeR.add_le_add_right (-𝟙) h₂
    rw [zero_add,add_assoc,add_neg_cancel,add_zero] at h₃
    exact ⟨h₃,TreeR.le_trans h₁ (TreeR.le_of_lt TreeR.zero_lt_one)⟩
  have hb := potential_change i q k
  have hc := TreeR.neg_le_neg hb.2
  rw [neg_neg] at hc
  have hd := ha.plus (show Tiny (CNNA.PaperEPrototype.increment i q (turn q k))
    (reciprocal*capacity q+reciprocal*capacity q) from ⟨hc,hb.1⟩)
  rw [CNNA.PaperEPrototype.endpoints,halfMeasure,neg_add,add_assoc,add_assoc,neg_add_cancel,add_zero,mul_assoc] at hd
  exact hd

theorem arm_rate (hh : Native p c U U T R) (hq : ceiling q ≤ P)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (i : Bool) :
    ConvergesTo (μ (perBlock p g K q i)) (h2*capacity q) := by
  apply CNNA.PaperELag.Mean.converges
  apply CNNA.PaperELag.Mean.replace (CNNA.PaperELag.Mean.const (h2*capacity q))
    (K := 𝟙+(reciprocal*capacity q+reciprocal*capacity q))
  intro k
  rw [prefix_sum,CNNA.PaperELag.total_const]
  exact arm_deviation g hh hq hk hg i k

end CNNA.PaperETracking
