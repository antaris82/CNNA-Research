import Stretch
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
open CNNA.PaperEPrototype.ReturnStep
variable {ε e : F}

theorem robust_window (g : FFLateralSite)
    (ha : Captures p c q m W z false a) (hb : Captures p c q m W z true b)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hn : L u n) (hm : L (n+B*h) m)
    (hc : ∀ k, L u k → Covers (K+K) (e+e+(e+e)) B k m) (he : 𝟘 < e)
    (hε : 𝟘 < ε) (ht : loss B ε ≤ e) (hh : 𝟙+𝟙 < num h*e) :
    ∃ i, L n i ∧ Lt i (n+B*h) ∧ RobustBlock p c g W K m z a b i ε := by
  rcases many_windows (g:=g) (b:=b) ha hk hg hn hm hc he hε ht with h₀|h₀
  · exact h₀
  have h₁ := (pair_bounds g ha hb hk hg (TreeN.le_trans (TreeN.le_add n (B*h)) hm)).2
  have h₂ := (pair_bounds g ha hb hk hg hm).1
  have h₃ := TreeR.le_trans h₀ h₂
  rw [TreeR.natR_add] at h₃
  have h₄ := TreeR.add_le_add_right (num (B*h)) h₁
  rw [add_right_comm _ (𝟙+𝟙)] at h₄
  have he' := ltplus (TreeR.le_refl (pairMass p c g W K m z a b n+num (B*h))) hh
  exact False.elim (TreeR.not_lt_of_le (TreeR.le_trans h₃ h₄) he')

def GapLaw (K : F) (J : TreeN) (ε : F) : Prop :=
  ∀ {p : N} {c : Site} (g : FFLateralSite)
    {m : TreeN} {W : H p → H p} {z : TreeZ} {a b n : TreeN},
    Captures p c q m W z false a → Captures p c q m W z true b →
    L u n → L (n+J) m →
    ∃ i, L n i ∧ Lt i (n+J) ∧ RobustBlock p c g W K m z a b i ε

theorem robust_gap (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    ∃ (w : TreeN) (ε : F), 𝟘 < ε ∧ ε < 𝟙 ∧ GapLaw K (s w) ε := by
  have hK := TreeR.add_le_add_left K hk
  rw [add_zero] at hK
  have hP := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) hK
  rw [mul_comm P K,mul_comm P (K+K)] at hP
  obtain ⟨B,δ,hd,hc⟩ := cover_all (K:=K+K) (TreeR.le_trans hg hP)
  let e := c109Half*(c109Half*δ)
  have he : 𝟘 < e := TreeR.mul_pos c109_half_pos (TreeR.mul_pos c109_half_pos hd)
  obtain ⟨ε,hε,hε',ht⟩ := tolerance B e he
  obtain ⟨d,h⟩ := TreeR.exists_inv_of_apart (Or.inr he : RApart e 𝟘)
  obtain ⟨j,hj⟩ := TreeR.archimedean (d*(𝟙+𝟙))
  have hh := TreeR.mul_lt_mul_of_pos_left he hj
  rw [← mul_assoc,h,one_mul,mul_comm e] at hh
  refine ⟨B*j,ε,hε,hε',?_⟩
  intro p c g m W z a b n ha hb hn hm
  have hs := TreeN.add_le_add_left n (TreeN.le_succ (B*j))
  have hc' (k : TreeN) (hl : L u k) : Covers (K+K) (e+e+(e+e)) B k m := by
    unfold e
    rw [half_split,half_split]
    exact hc k m hl
  obtain ⟨i,hi,hi',hv⟩ := robust_window g ha hb hk hg hn (TreeN.le_trans hs hm) hc' he hε ht hh
  exact ⟨i,hi,TreeN.lt_of_lt_of_le hi' hs,hv⟩

local notation "Z" => TreeZ.ofN
theorem gap_settings {T R : H p → H p} (hh : Native p c r173RotationOne r173RotationOne T R)
    (g : FFLateralSite) (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) :
    ∃ (w : TreeN) (ε : F), 𝟘 < ε ∧ ε < 𝟙 ∧ ∀ m n x d : TreeN, L u n → L (n+s w) m →
        let r := x+d
        let V := recordStep p c T (Z r) (-Z r)
        (∃ i, L n i ∧ Lt i (n+s w) ∧ RobustBlock p c g V K m 𝟘 r r i ε) ∧
        (∃ i, L n i ∧ Lt i (n+s w) ∧ RobustBlock p c g V K m (-Z d) x (r+d) i ε) := by
  obtain ⟨w,ε,hε,hε',hw⟩ := robust_gap hk hg
  refine ⟨w,ε,hε,hε',fun m n x d hn hm => ?_⟩
  obtain ⟨ha,hb,hc,hd⟩ := capture_switch hh q m x d
  exact ⟨hw g ha hb hn hm,hw g hc hd hn hm⟩

end CNNA.PaperEEmpty
