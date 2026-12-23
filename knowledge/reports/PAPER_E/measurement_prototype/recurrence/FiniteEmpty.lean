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

def Quiet (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (i : Bool) (a l k : TreeN) :=
  ∀ t, L (station a k) t → Lt t (station a (s k)) →
    lamp p g (atRound p c g W K (launchAt p c q m z) l i t) < 𝟙

theorem quiet_of_same {l C : TreeN} {x x' : F}
    (hs : L (station a (s k)) l)
    (h₁ : Marking p g K (received p c W m z i) (station a k) C x)
    (h₂ : Marking p g K (received p c W m z i) (station a (s k)) C x') :
    Quiet p c g W K m z i a l k := by
  intro t ht ht'
  rw [CNNA.PaperEActivation.front p c g W K _ i (TreeN.le_trans (TreeN.succ_le_of_lt ht') hs)]
  exact no_completion h₁ h₂ ht ht'

private theorem total_growth {x y w v : F}
    (hg : x+num h*δ ≤ y) (hu : w ≤ v) (hh : (𝟙:F)+𝟙 ≤ num h*δ) :
    P*(x+w)+(P+P) ≤ P*(y+v) := by
  have he := TreeR.add_le_add (TreeR.le_trans (TreeR.add_le_add_left x hh) hg) hu
  rw [add_right_comm x] at he
  have h' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) he
  rwa [left_distrib P (x+w),left_distrib P 𝟙,mul_one] at h'

private theorem count_bound
    (ha : Captures p c q m W z false a) (hb : Captures p c q m W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hn : L u n) (hm : L (n+B*h) m)
    (hc : ¬¬ Covers K δ B n (n+B*h)) (hh : (𝟙:F)+𝟙 ≤ num h*δ)
    {A D : TreeN → TreeN} {e f : TreeN → F}
    (hx : ∀ j, L j (n+B*h) →
      Marking p g K (received p c W m z false) (station a j) (A j) (e j))
    (hy : ∀ j, L j (n+B*h) →
      Marking p g K (received p c W m z true) (station b j) (D j) (f j)) :
    ¬ L (A n + D n + B*h) (A (n+B*h) + D (n+B*h)) := by
  intro hcount
  apply hc
  intro hit
  let M := n+B*h
  have ht := TreeN.le_add n (B*h)
  have he := TreeN.le_refl M
  have hw := (marking_mono (hy n ht) (hy M he) (station_mono b ht)).2
  have growth := total_growth (captured_growth ha hk hg hn hm hit hx) hw hh
  have bound := TreeN.le_trans ht hm
  have hr₁ := station_barrier g ha hk hg hn bound
  have hr₂ := station_barrier g hb hk hg hn bound
  have hr₃ := station_barrier g ha hk hg (TreeN.le_trans hn ht) hm
  have hr₄ := station_barrier g hb hk hg (TreeN.le_trans hn ht) hm
  have excess := excess_from_mass _ _ _ _ (TreeR.add_le_add hr₁.2 hr₂.2)
    (CNNA.Elastic.sum_pos (above_pos hk hr₃.1) (above_pos hk hr₄.1)) growth
  have start := joined_ledger _ _ _ _ _ _ _ _ (marked_ledger (hx n ht)) (marked_ledger (hy n ht))
  have finish := joined_ledger _ _ _ _ _ _ _ _ (marked_ledger (hx M he)) (marked_ledger (hy M he))
  have hy' : received p c W m z false (station a M) + received p c W m z true (station b M) =
      received p c W m z false (station a n) + received p c W m z true (station b n) + P*num (B*h) := by
    unfold M
    rw [station_dose_pair ha hb hm,station_dose_pair ha hb bound,TreeR.natR_add,left_distrib]
  exact endpoint_count (A n+D n) (A M+D M) (B*h) _ _ _ _ _ _ start finish hy' excess hcount

theorem finite_empty
    (ha : Captures p c q m W z false a) (hb : Captures p c q m W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hn : L u n) (hm : L (n+B*h) m)
    (hc : ¬¬ Covers K δ B n (n+B*h)) (hh : (𝟙:F)+𝟙 ≤ num h*δ)
    (hx : MarkedThrough p g K (received p c W m z false) (station a (n+B*h)))
    (hy : MarkedThrough p g K (received p c W m z true) (station b (n+B*h))) :
    ∃ k, L n k ∧ Lt k (n+B*h) ∧ ∀ l, L (station a (s k)) l → L (station b (s k)) l →
       Quiet p c g W K m z false a l k ∧ Quiet p c g W K m z true b l k := by
  obtain ⟨C,E,hA⟩ := finite_path hx
  obtain ⟨D,F',hD⟩ := finite_path hy
  let M := n+B*h
  let c₁ := fun j => C (station a j)
  let c₂ := fun j => D (station b j)
  have h₁ (j : TreeN) (hj : L j M) := hA _ (station_mono a hj)
  have h₂ (j : TreeN) (hj : L j M) := hD _ (station_mono b hj)
  have low := count_bound (A := c₁) (D := c₂) (e := fun j => E (station a j))
    (f := fun j => F' (station b j)) ha hb hk hg hn hm hc hh h₁ h₂
  have m₁ (j : TreeN) (hj : Lt j (B*h)) : L (c₁ (n+j)) (c₁ (n+s j)) :=
    (marking_mono (h₁ _ (TreeN.add_le_add_left n (TreeN.le_of_lt hj)))
      (h₁ _ (TreeN.add_le_add_left n (TreeN.succ_le_of_lt hj)))
      (station_mono a (TreeN.add_le_add_left n (TreeN.le_succ j)))).1
  have m₂ (j : TreeN) (hj : Lt j (B*h)) : L (c₂ (n+j)) (c₂ (n+s j)) :=
    (marking_mono (h₂ _ (TreeN.add_le_add_left n (TreeN.le_of_lt hj)))
      (h₂ _ (TreeN.add_le_add_left n (TreeN.succ_le_of_lt hj)))
      (station_mono b (TreeN.add_le_add_left n (TreeN.le_succ j)))).1
  obtain ⟨j,hj,he,hf⟩ := short_path (fun j => c₁ (n+j)) (fun j => c₂ (n+j))
    (B*h) m₁ m₂ (by rw [TreeN.add_zero]; exact low)
  refine ⟨n+j,TreeN.le_add n j,TreeN.add_lt_add_left n hj,fun l hl hu => ?_⟩
  have h' := TreeN.add_le_add_left n (TreeN.succ_le_of_lt hj)
  have h'' := TreeN.add_le_add_left n (TreeN.le_of_lt hj)
  have u₁ := h₁ _ h'
  have u₂ := h₂ _ h'
  unfold c₁ at he
  unfold c₂ at hf
  rw [he,TreeN.add_succ] at u₁
  rw [hf,TreeN.add_succ] at u₂
  exact ⟨quiet_of_same hl (h₁ _ h'') u₁,quiet_of_same hu (h₂ _ h'') u₂⟩

end CNNA.PaperEEmpty
