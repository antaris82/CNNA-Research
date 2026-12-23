import TerminalMarks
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

def station (a j : TreeN) := tick j + a
def received (p : N) (c : Site) (W : H p → H p) (m : TreeN) (z : TreeZ) (i : Bool) :=
  Y p c W (launchAt p c q m z) i

theorem station_mono (a : TreeN) {j l : TreeN} (hl : L j l) : L (station a j) (station a l) :=
  TreeN.add_le_add_right a (tick_mono hl)

theorem station_dose (hc : Captures p c q m W z i a) (hm : L k m) :
    received p c W m z i (station a k) = P*acc i q k := by
  rw [received,CNNA.PaperEActivation.drive,station,current_bank hc,CNNA.PaperETrain.delay,settled p q hm]
  rfl

theorem station_dose_pair (ha : Captures p c q m W z false a)
    (hb : Captures p c q m W z true b) (hm : L k m) :
    received p c W m z false (station a k) + received p c W m z true (station b k) =
    P*num k := by
  rw [station_dose ha hm,station_dose hb hm,← left_distrib,total_input,ideal_unit,mul_one]

theorem station_barrier (g : FFLateralSite) (hc : Captures p c q m W z i a)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hle : L u k) (hm : L k m) :
    let r := backlog p g P K (received p c W m z i) (station a k)
    Above 𝟙 K r ∧ r ≤ P := by
  obtain ⟨j,hj⟩ := TreeN.exists_of_le (station_mono a hle)
  have he := captured_barrier g hc (TreeN.le_trans hle hm) hk hg j o
  dsimp only [CNNA.PaperETracking.snapshot] at he
  rw [realization] at he
  rw [hj]
  exact he

theorem above_pos {x : F} (hk : 𝟘 ≤ K) (hr : Above 𝟙 K x) : 𝟘 < x := by
  have he := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hr
  rw [← right_distrib] at he
  have hx : RApart x 𝟘 := TreeR.apart_of_apart_mul_right (Or.inr he)
  rcases hx with hn|hn
  · have hu := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt hn)
    rw [mul_zero] at hu
    have ht := TreeR.add_le_add hu hu
    rw [zero_add] at ht
    exact False.elim (TreeR.not_lt_of_le ht (TreeR.lt_of_lt_of_le TreeR.zero_lt_one hr))
  · exact hn

private theorem offset_le {C : TreeN} {d : F}
    (hc : Captures p c q m W z false a)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hm : L k m)
    (hx : Marking p g K (received p c W m z false) (station a k) C d) :
    𝟘 ≤ d ∧ d ≤ acc false q k := by
  have hlo := (marking_mono (.start : Marking p g K (received p c W m z false) o o 𝟘)
      hx (TreeN.zero_le _)).2
  have ht := (captured_block g hc (TreeR.le_of_lt ceiling_lt) hk hg hm o).1
  dsimp only [CNNA.PaperETracking.snapshot] at ht
  rw [realization] at ht
  change mass p g (walk p g P K (received p c W m z false) (station a k)) ≤ acc false q k at ht
  rw [split_mass hx] at ht
  have h := TreeR.add_le_add_right d (CNNA.PaperEActivation.nonneg C)
  rw [zero_add] at h
  exact ⟨hlo,TreeR.le_trans h ht⟩

private theorem cancel_price {x y : F} (h : P*x ≤ P*y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  exact fun ha => TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left price_pos ha)

theorem captured_growth (hc : Captures p c q m W z false a) (hk : 𝟘 ≤ K)
    (hg : 𝟙 ≤ K*P) (hn : L u n) (hm : L (n+B*h) m)
    (hv : Covers K δ B n (n+B*h))
    {C : TreeN → TreeN} {d : TreeN → F}
    (hx : ∀ j, L j (n+B*h) →
      Marking p g K (received p c W m z false) (station a j) (C j) (d j)) :
    d n + num h*δ ≤ d (n+B*h) := by
  have step (k : TreeN) (hl : L n k) (hu : L (k+B) (n+B*h)) :
      d k + δ ≤ d (k+B) := by
    have ht := TreeN.le_trans (TreeN.le_add k B) hu
    obtain ⟨ho,hd⟩ := offset_le hc hk hg (TreeN.le_trans ht hm) (hx k ht)
    obtain ⟨j,l,v,hj,hj',he,hδ,ht'⟩ := hv k (d k) hl hu ho hd
    have hjm := TreeN.le_trans (TreeN.le_trans hj' hu) hm
    have hy : received p c W m z false (station a j) =
        P*d k + num l*P + P*v := by
      rw [station_dose hc hjm,he,left_distrib,left_distrib,mul_comm P (num l)]
    have hr := station_barrier g hc hk hg (TreeN.le_trans hn (TreeN.le_trans hl hj)) hjm
    have hg' := offset_window (hx k ht) (hx j (TreeN.le_trans hj' hu)) (hx (k+B) hu)
      (station_mono a hj) (station_mono a hj') hk hr.1 hr.2 hy ht'
    apply cancel_price
    rw [left_distrib]
    exact TreeR.le_trans (TreeR.add_le_add_left _ (TreeR.mul_le_mul_of_nonneg_left
      (TreeR.le_of_lt price_pos) hδ)) hg'
  suffices hi : ∀ j, L j h → d n + num j*δ ≤ d (n+B*j) from hi h (TreeN.le_refl h)
  intro j hj
  induction j with
  | nil =>
    change d n + 𝟘*δ ≤ d (n+B*o)
    rw [zero_mul,add_zero,TreeN.mul_zero,TreeN.add_zero]
    exact TreeR.le_refl _
  | cons e j ih =>
    cases e
    have hl := TreeN.le_trans (TreeN.le_succ j) hj
    have hq := TreeN.add_le_add_left n (TreeN.mul_le_mul_left B (show L (s j) h from hj))
    have hz : n + B*s j = n + B*j + B := by rw [TreeN.mul_succ,TreeN.add_comm B,TreeN.add_assoc]
    rw [hz] at hq
    have hs := step (n+B*j) (TreeN.le_add n _) hq
    change d n + num (s j)*δ ≤ d (n+B*s j)
    rw [hz,← TreeN.add_one j,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,← add_assoc]
    exact TreeR.le_trans (TreeR.add_le_add_right δ (ih hl)) hs

end CNNA.PaperEEmpty
