import MatchedOutletStop

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.OutletFirstHit CNNA.MatchedOutletStop
open CNNA.D2AngleNames CNNA.D2AngleGlobal
namespace CNNA.OutletLatch
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT

def residualStep (b : TreeN) (q v : Q) : Q :=
  if v≤q then v else (cl104AQ b*cl104AQ b)*v

def residualRun (b : TreeN) (q : Q) : TreeN → Q
  | [] => 𝟙
  | _::n => residualStep b q (residualRun b q n)

theorem run_until (b : TreeN) (q : Q) (hq : 𝟘<q) (j : TreeN) (hj : L j (stop b q hq)) :
    residualRun b q j=rationalSurvival b j := by
  induction j with
  | nil => rfl
  | cons d j ih =>
    cases d
    have hle := TreeN.le_trans (TreeN.le_succ j) hj
    have hlt := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self j) hj
    have hq' : q<rationalSurvival b j := TreeR.lt_of_ofQ_lt (by rw [survival_read]; exact stop_before b q hq j hlt)
    change residualStep b q (residualRun b q j)=rationalSurvival b (s j)
    rw [ih hle]
    unfold residualStep
    rw [ite_eq_right (fun h => TOField.not_lt_of_le h hq')]
    rfl

theorem run_stop_hit (b : TreeN) (q : Q) (hq : 𝟘<q) :
    residualRun b q (stop b q hq)≤q := by
  rw [run_until b q hq _ (TreeN.le_refl _)]
  exact TreeR.le_of_ofQ_le (by rw [survival_read]; exact stop_hit b q hq)

theorem run_stays (b : TreeN) (q : Q) (hq : 𝟘<q) (d : TreeN) :
    residualRun b q (stop b q hq+d)=residualRun b q (stop b q hq) := by
  induction d with
  | nil =>
    change residualRun b q (stop b q hq+o)=_
    rw [TreeN.add_zero]
  | cons c d ih =>
    cases c
    change residualRun b q (stop b q hq+s d)=_
    rw [TreeN.add_succ]
    change residualStep b q (residualRun b q (stop b q hq+d))=_
    rw [ih,residualStep,ite_eq_left (run_stop_hit b q hq)]

theorem run_after (b : TreeN) (q : Q) (hq : 𝟘<q) (j : TreeN) (h : L (stop b q hq) j) :
    residualRun b q j=residualRun b q (stop b q hq) := by
  obtain ⟨d,hd⟩ := TreeN.exists_of_le h
  rw [hd]
  exact run_stays b q hq d

theorem run_active_iff (b : TreeN) (q : Q) (hq : 𝟘<q) (j : TreeN) :
    q<residualRun b q j ↔ Lt j (stop b q hq) := by
  constructor
  · intro h
    rcases TreeN.le_or_lt (stop b q hq) j with hle|hlt
    · rw [run_after b q hq j hle] at h
      exact False.elim (TOField.not_lt_of_le (run_stop_hit b q hq) h)
    · exact hlt
  · intro h
    rw [run_until b q hq j (TreeN.le_of_lt h)]
    exact TreeR.lt_of_ofQ_lt (by rw [survival_read]; exact stop_before b q hq j h)

theorem matched_latch_active (i : Bool) (z : CSeq Q × CSeq Q)
    (hz : r173RotationUnit (value z)) (hs : 𝟘≤ground i (value z) (s o)) (b j : TreeN) :
    let q := target (survivalTargetName i z hz hs) b
    q<residualRun b q j ↔ Lt j (matchedStop i z hz hs b) :=
  run_active_iff b _ (target_interval (survivalTargetName i z hz hs) b).1 j

end CNNA.OutletLatch
