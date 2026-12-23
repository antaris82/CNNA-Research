import ResidualBarrier
import GainBridge
import LocalGate
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperETracking
namespace CNNA.PaperEBarrier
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

private theorem scale_up {K x y : F} (hk : 𝟘 ≤ K) (h : x ≤ y) :
    K*x+K*x ≤ K*y+K*y :=
  TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hk h) (TreeR.mul_le_mul_of_nonneg_left hk h)

theorem below_barrier (p : N) (g : FFLateralSite) {K : F} (hk : 𝟘 ≤ K)
    (hg : 𝟙 ≤ K*P) (y : TreeN → F) (hy : ∀ t, y t ≤ y (s t)) (t : TreeN)
    (hl : ¬ Above 𝟙 K (backlog p g P K y t)) :
    backlog p g P K y t = y t := by
  induction t with
  | nil =>
    change y o + -(P*𝟘) = y o
    rw [mul_zero,neg_zero,add_zero]
  | cons d t ih =>
    cases d
    let x := backlog p g P K y t + (y (s t) + -y t)
    change ¬ Above 𝟙 K (backlog p g P K y (s t)) at hl
    rw [backlog_step] at hl
    have hu : ¬ Above 𝟙 K x := fun he => hl (persistent hg (TreeR.le_refl _) he)
    have hpos : backlog p g P K y t ≤ x := by
      have v := TreeR.add_le_add_right (-y t) (hy t)
      rw [add_neg_cancel] at v
      have h := TreeR.add_le_add_left (backlog p g P K y t) v
      rwa [add_zero] at h
    have hsmall := ih (fun h => hu (TreeR.le_trans h (scale_up hk hpos)))
    have hd : K*(x + -P) ≤ 𝟘 := by
      apply TreeR.le_of_not_lt
      intro hd
      rw [left_distrib,mul_neg] at hd
      have v := TreeR.add_lt_add_right (K*P) hd
      rw [zero_add,add_assoc,neg_add_cancel,add_zero] at v
      have v' := TreeR.le_of_lt (TreeR.lt_of_le_of_lt hg v)
      have vv := TreeR.add_le_add v' (TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) v')
      rw [add_zero] at vv
      exact hu vv
    change backlog p g P K y (s t) = y (s t)
    rw [backlog_step,residualStep,fraction_zero hd,mul_zero,neg_zero,add_zero,hsmall,
      add_left_comm,add_neg_cancel,add_zero]

theorem first_total (i : Bool) : acc i q u + acc i q u = 𝟙 := by
  change 𝟘 + deposit i (turn q o) + (𝟘 + deposit i (turn q o)) = 𝟙
  rw [zero_add,turn_zero]
  cases i
  · change c109Half*(𝟙*𝟙)+c109Half*(𝟙*𝟙) = 𝟙
    rw [one_mul,mul_one,c109_half_double]
  · change c109Half*((-𝟙)*(-𝟙))+c109Half*((-𝟙)*(-𝟙)) = 𝟙
    rw [neg_mul,mul_neg (𝟙:F),neg_neg,one_mul,mul_one,c109_half_double]

theorem captured_barrier {p : N} {c : Site} (g : FFLateralSite) {K : F}
    {n a : TreeN} {W : H p → H p} {z : TreeZ} {i : Bool}
    (hc : Captures p c q n W z i a) (hn : L u n) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (j r : TreeN) :
    let t := tick u + a + j
    let v := CNNA.PaperETracking.snapshot p c g W K q n z t r
    let d := bank p c i v.wire o t + -(P*mass p g (v.used i))
    Above 𝟙 K d ∧ d ≤ P := by
  let y := CNNA.PaperEActivation.drive p c W (launchAt p c q n z) i
  have hm : ∀ t, y t ≤ y (s t) := fun t => ((drive_window hc).2 t).1
  have h₁ : Above 𝟙 K (backlog p g P K y (tick u+a)) := by
    apply TreeR.le_of_not_lt
    intro hl
    have h := below_barrier p g hk hg y hm (tick u+a) (fun hh => TreeR.not_lt_of_le hh hl)
    rw [h] at hl
    unfold y CNNA.PaperEActivation.drive at hl
    rw [← left_distrib,current_bank hc,CNNA.PaperETrain.delay,settled p q hn,
      ← left_distrib,first_total,mul_one] at hl
    exact TreeR.not_lt_of_le hg hl
  have hm' : ∀ t, 𝟘 ≤ y (s t) + -y t := by
    intro t
    have v := TreeR.add_le_add_right (-y t) (hm t)
    rwa [add_neg_cancel] at v
  let t := tick u + a + j
  have hu := (captured_tracking g hc (TreeR.le_of_lt ceiling_lt) hk hg t r).2
  dsimp only
  constructor
  · rw [CNNA.PaperETracking.snapshot,realization]
    exact suffix p g y hk hg (TreeR.le_refl _) hm' (tick u+a) h₁ j
  · let m := mass p g ((CNNA.PaperETracking.snapshot p c g W K q n z t r).used i)
    have h := TreeR.add_le_add_right (-(P*m)) hu
    change bank p c i (CNNA.PaperETracking.snapshot p c g W K q n z t r).wire o t + -(P*m) ≤ m*P+P+ -(P*m) at h
    rwa [mul_comm m P,add_right_comm,add_neg_cancel,zero_add] at h

end CNNA.PaperEBarrier
