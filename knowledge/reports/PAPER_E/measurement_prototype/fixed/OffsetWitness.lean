import CaptureBarrier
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
inductive Marking (p : N) (g : FFLateralSite) (K : F) (y : TreeN → F) :
    TreeN → TreeN → F → Prop
  | start : Marking p g K y o o 𝟘
  | complete {t m b} : Marking p g K y t m b →
      lamp p g (output p g P K y t) = 𝟙 → Marking p g K y (s t) (m+u) b
  | short {t m b} : Marking p g K y t m b →
      lamp p g (output p g P K y t) < 𝟙 →
      Marking p g K y (s t) m (b + lamp p g (output p g P K y t))

variable {p : N} {g : FFLateralSite} {K : F} {y : TreeN → F} {t m : TreeN} {b : F}

theorem fresh_mass (p : N) (g : FFLateralSite) (K : F) (y : TreeN → F) (t : TreeN) :
    mass p g (walk p g P K y (s t)) =
      lamp p g (output p g P K y t) + mass p g (walk p g P K y t) := by
  change lamp p g (output p g P K y t) + mass p g (shift p g (walk p g P K y t)) = _
  rw [(live_shift p g (live_walk p g P K y t)).2]

theorem split_mass (h : Marking p g K y t m b) :
    mass p g (walk p g P K y t) = num m + b := by
  induction h with
  | start => change (𝟘:F) = 𝟘+𝟘; rw [zero_add]
  | complete _ he ih =>
    rw [fresh_mass,he,ih,TreeR.natR_add,TreeR.natR_one,add_comm _ 𝟙,add_assoc]
  | short _ _ ih =>
    rw [fresh_mass,ih,add_left_comm,add_comm (lamp _ _ _)]

theorem verified_preload (h : Marking p g K y t m b)
    (lo : 𝟘 ≤ backlog p g P K y t) (hi : backlog p g P K y t < P) :
    CNNA.LocalGate.Spec P (y t + -(P*b)) m (backlog p g P K y t) := by
  refine ⟨?_,lo,hi⟩
  rw [backlog,split_mass h,left_distrib,neg_add,mul_comm P (num m),
    ← add_assoc (y t),← add_assoc,add_left_comm (num m * P) (y t),add_neg_cancel,add_zero]

theorem changed_offset {X M d v : F} {l : TreeN}
    (hk : 𝟘 ≤ K) (hm : M = num m + b)
    (lo : Above 𝟙 K (X + -(P*M))) (hi : X + -(P*M) ≤ P)
    (he : X = P*d + num l*P + v) (hv : K*v + K*v < 𝟙) (hdb : d ≤ b) :
    ¬ P*b < P*d + v := by
  intro hsmall
  let r := X + -(P*M)
  let e := P*d + v + -(P*b)
  have ep : (𝟘:F) < e := by
    have hu := TreeR.add_lt_add_right (-(P*b)) hsmall
    rwa [add_neg_cancel] at hu
  have ev : e ≤ v := by
    have hu := TreeR.add_le_add_right v (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) hdb)
    have hw := TreeR.add_le_add_right (-(P*b)) hu
    rwa [add_right_comm (P*b),add_neg_cancel,zero_add] at hw
  have er : ¬ r ≤ e := by
    have he' := TreeR.lt_of_le_of_lt (TreeR.add_le_add
      (TreeR.mul_le_mul_of_nonneg_left hk ev) (TreeR.mul_le_mul_of_nonneg_left hk ev)) hv
    exact fun h => TreeR.not_lt_of_le (TreeR.le_trans lo
      (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hk h)
        (TreeR.mul_le_mul_of_nonneg_left hk h))) he'
  have low := TreeR.add_le_add_right (-e) (show e ≤ r from TreeR.le_of_not_lt (fun x => er (TreeR.le_of_lt x)))
  rw [add_neg_cancel] at low
  have up := TreeR.add_lt_add_right (r + -e) ep
  rw [zero_add,add_left_comm,add_neg_cancel,add_zero] at up
  have ha : CNNA.LocalGate.Spec P (num l*P) m (r + -e) := by
    refine ⟨?_,low,TreeR.lt_of_lt_of_le up hi⟩
    have hj : num m * P + r = X + -(P*b) := by
      unfold r
      rw [hm,left_distrib,neg_add,mul_comm P (num m),← add_assoc X,
        ← add_assoc,add_left_comm (num m*P) X,add_neg_cancel,add_zero]
    have hx : X + -(P*b) = num l*P + e := by
      unfold e
      rw [he,add_comm (P*d) (num l*P),add_assoc (num l*P) (P*d),add_assoc]
    rw [← add_assoc,hj,hx,add_assoc,add_neg_cancel,add_zero]
  have hb : CNNA.LocalGate.Spec P (num l*P) l 𝟘 :=
    ⟨add_zero _,TreeR.le_refl _,price_pos⟩
  have a := congrArg (fun x : F => x+e) (CNNA.LocalGate.unique price_pos ha hb).2
  change r+ -e+e = 𝟘+e at a
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at a
  exact er (by rw [a];exact TreeR.le_refl _)

theorem captured_shift {c : Site} {n a j l : TreeN} {W : H p → H p}
    {z : TreeZ} {i : Bool} (hc : Captures p c q n W z i a) (hn : L u n)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (r : TreeN) {d v : F}
    (h : Marking p g K (CNNA.PaperEActivation.drive p c W (launchAt p c q n z) i)
      (tick u+a+j) m b)
    (he : integrate p q n i a (tick u+a+j) = P*d + num l*P + v)
    (hv : K*v + K*v < 𝟙) (hdb : d ≤ b) :
    let t' := tick u+a+j
    let x := CNNA.PaperETracking.snapshot p c g W K q n z t' r
    mass p g (x.used i) = num m + b ∧ P*d + v ≤ P*b := by
  have hh := captured_barrier g hc hn hk hg j r
  dsimp only [CNNA.PaperETracking.snapshot] at hh ⊢
  rw [realization] at hh ⊢
  refine ⟨split_mass h,TreeR.le_of_not_lt ?_⟩
  apply changed_offset hk (split_mass h) hh.1 hh.2 (l := l) _ hv hdb
  rw [CNNA.PaperEActivation.built,current_bank hc]
  exact he

end CNNA.PaperEBarrier
