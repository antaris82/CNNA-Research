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

private theorem keep_count {x y w e : F} {A J : TreeN} (he : 𝟘 ≤ e)
    (hx : x + num A ≤ y + num J*e) (hy : y ≤ w) :
    x + num A ≤ w + num (s J)*e := by
  have ht := TreeR.add_le_add (TreeR.le_trans hx (TreeR.add_le_add_right _ hy)) he
  rw [add_zero,add_assoc] at ht
  rw [← TreeN.add_one J,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul]
  exact ht

private theorem next_count {x y w e : F} {A J : TreeN}
    (hx : x + num A ≤ y + num J*e) (hy : y + 𝟙 ≤ w + e) :
    x + num (s A) ≤ w + num (s J)*e := by
  have ht := TreeR.le_trans (TreeR.add_le_add_right 𝟙 hx)
    (by
      rw [add_right_comm y]
      exact TreeR.add_le_add_right (num J*e) hy)
  rw [add_right_comm w e,add_assoc w,add_assoc x] at ht
  rw [← TreeN.add_one J,← TreeN.add_one A,TreeR.natR_add,TreeR.natR_add,TreeR.natR_one,
    right_distrib,one_mul]
  exact ht

theorem robust_run (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (K : F)
    (m : TreeN) (z : TreeZ) (a b k J : TreeN) {ε : F} (he : 𝟘 < ε) :
    (∃ j, L k j ∧ Lt j (k+J) ∧ RobustBlock p c g W K m z a b j ε) ∨
    ∃ A B, A+B=J ∧
      stationMass p c g W K m z false a k + num A ≤
        stationMass p c g W K m z false a (k+J) + num J*(ε+ε) ∧
      stationMass p c g W K m z true b k + num B ≤
        stationMass p c g W K m z true b (k+J) + num J*(ε+ε) := by
  induction J with
  | nil =>
    right
    refine ⟨o,o,rfl,?_,?_⟩
    all_goals
      rw [show ([] : TreeN) = o from rfl,TreeN.add_zero,show num o = 𝟘 from rfl,zero_mul]
      exact TreeR.le_refl _
  | cons d J ih =>
    cases d
    have hh := TreeN.add_succ k J
    rw [show UnitChild.only :: J = s J from rfl,hh]
    rcases ih with ⟨j,hj,hj',hr⟩|⟨A,B,hAB,hA,hB⟩
    · exact .inl ⟨j,hj,TreeN.lt_of_lt_of_le hj' (TreeN.le_succ _),hr⟩
    rcases robust_tick p c g W K m z a b (k+J) he with hq|⟨ha,hb⟩|⟨ha,hb⟩
    · exact .inl ⟨k+J,TreeN.le_add k J,TreeN.lt_succ_self _,hq⟩
    · exact .inr ⟨s A,B,by rw [TreeN.succ_add,hAB],next_count hA ha,
        keep_count (TreeR.le_of_lt (CNNA.Elastic.sum_pos he he)) hB hb⟩
    · exact .inr ⟨A,s B,by rw [TreeN.add_succ,hAB],
        keep_count (TreeR.le_of_lt (CNNA.Elastic.sum_pos he he)) hA ha,next_count hB hb⟩

end CNNA.PaperEEmpty
