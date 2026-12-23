import MassHit
import RobustRun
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
local notation "A" => stationMass p c g W K m z false a
local notation "D" => stationMass p c g W K m z true b
local notation "J" => pairMass p c g W K m z a b
local notation "R" => RobustBlock p c g W K m z a b
variable {ε e : F}

theorem stretch (g : FFLateralSite) (ha : Captures p c q m W z false a)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hn : L u k) (hm : L (k+B) m)
    (hc : Covers (K+K) (e+e+(e+e)) B k m) (he : 𝟘 < e)
    (hε : 𝟘 < ε) (ht : loss B ε ≤ e) (b : TreeN) :
    (∃ i, L k i ∧ Lt i (k+B) ∧ RobustBlock p c g W K m z a b i ε) ∨
    pairMass p c g W K m z a b k + num B + e ≤ pairMass p c g W K m z a b (k+B) := by
  obtain ⟨j,h₁,h₂,hit⟩ := mass_hit g ha hk hg hn hm hc he
  obtain ⟨l,hl⟩ := TreeN.exists_of_le h₁
  obtain ⟨r,hr⟩ := TreeN.exists_of_le h₂
  have heq : B = l+r := by
    have h := hr
    rw [hl,TreeN.add_assoc] at h
    exact TreeN.add_left_cancel h
  have hle : loss l ε ≤ e := TreeR.le_trans
    (loss_mono hε (by rw [heq];exact TreeN.le_add l r)) ht
  have hre : loss r ε ≤ e := TreeR.le_trans
    (loss_mono hε (by rw [heq];exact TreeN.le_add_left r l)) ht
  have hleft := robust_run p c g W K m z a b k l hε
  rw [← hl] at hleft
  rcases hleft with ⟨i,hi,hi',hv⟩|⟨x,y,hxy,hx,hy⟩
  · exact Or.inl ⟨i,hi,TreeN.lt_of_lt_of_le hi' h₂,hv⟩
  have hright := robust_run p c g W K m z a b j r hε
  rw [← hr] at hright
  rcases hright with ⟨i,hi,hi',hv⟩|⟨w,t,hwt,hw,ht'⟩
  · exact Or.inl ⟨i,TreeN.le_trans h₁ hi,hi',hv⟩
  right
  have h₃ := hit x (TreeR.le_trans hx (TreeR.add_le_add_left _ hle))
  have h₄ := TreeR.le_trans hy (TreeR.add_le_add_left _ hle)
  have h₅ := add_budget (TreeR.le_trans hw (TreeR.add_le_add_left _ hre))
    (TreeR.le_trans ht' (TreeR.add_le_add_left _ hre))
  rw [← TreeR.natR_add,hwt] at h₅
  have h₆ := gain_budget h₃ h₄ h₅ (j:=num l)
    (by rw [← TreeR.natR_add,hxy]) (TreeR.le_refl _)
  rw [← TreeR.natR_add,← heq] at h₆
  exact h₆

theorem many_windows (ha : Captures p c q m W z false a)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (hn : L u n) (hm : L (n+B*h) m)
    (hc : ∀ k, L u k → Covers (K+K) (e+e+(e+e)) B k m) (he : 𝟘 < e)
    (hε : 𝟘 < ε) (ht : loss B ε ≤ e) :
    (∃ i, L n i ∧ Lt i (n+B*h) ∧ R i ε) ∨ J n + num (B*h) + num h*e ≤ J (n+B*h) := by
  induction h with
  | nil =>
    right
    change J n + num (B*o) + 𝟘*e ≤ J (n+B*o)
    rw [TreeN.mul_zero,TreeN.add_zero,zero_mul,add_zero]
    change J n + 𝟘 ≤ J n
    rw [add_zero]
    exact TreeR.le_refl _
  | cons d h ih =>
    cases d
    have hi : B*s h = B*h+B := by rw [TreeN.mul_succ,TreeN.add_comm]
    have hi' : n+B*s h = n+B*h+B := by rw [hi,TreeN.add_assoc]
    change L (n+B*s h) m at hm
    rw [hi'] at hm
    have hl := TreeN.le_add (n+B*h) B
    change (∃ i, L n i ∧ Lt i (n+B*s h) ∧ R i ε) ∨
      J n + num (B*s h) + num (s h)*e ≤ J (n+B*s h)
    rw [hi']
    rcases ih (TreeN.le_trans hl hm) with ⟨i,hi₁,hi₂,hv⟩|hprev
    · exact Or.inl ⟨i,hi₁,TreeN.lt_of_lt_of_le hi₂ hl,hv⟩
    have hg' := TreeN.le_trans hn (TreeN.le_add n (B*h))
    rcases stretch g ha hk hg hg' hm (hc _ hg') he hε ht b with ⟨i,hi₁,hi₂,hv⟩|hnext
    · exact Or.inl ⟨i,TreeN.le_trans (TreeN.le_add _ _) hi₁,hi₂,hv⟩
    right
    have hr := TreeR.le_trans (TreeR.add_le_add_right e (TreeR.add_le_add_right (num B) hprev)) hnext
    rw [hi,TreeR.natR_add,← TreeN.add_one h,TreeR.natR_add,TreeR.natR_one,
      right_distrib (num h) 𝟙 e,one_mul e,← add_assoc,← add_assoc,add_right_comm _ (num B)]
    exact hr

end CNNA.PaperEEmpty
