import OutletLatch

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NativeEuler CNNA.PaperFNativeSampling CNNA.OutletFirstHit CNNA.MatchedOutletStop CNNA.OutletLatch
open CNNA.D2AngleNames CNNA.D2AngleGlobal
namespace CNNA.PhysicalOutletLatch
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "V" => OmegaHaarNamedEnergyCompletion

def controlledStep (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u : C) (q : Q) (v : Q × V p) : Q × V p :=
  if v.1≤q then v else ((cl104AQ b*cl104AQ b)*v.1,CNNA.SixArm.step p c b u v.2)

def controlledRun (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u : C) (q : Q) (v : V p) : TreeN → Q × V p
  | [] => (𝟙,v)
  | _::n => controlledStep p c b u q (controlledRun p c b u q v n)

theorem controlled_fst (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u : C) (q : Q) (v : V p) (j : TreeN) :
    (controlledRun p c b u q v j).1=residualRun b q j := by
  induction j with
  | nil => rfl
  | cons d j ih =>
    cases d
    change (controlledStep p c b u q (controlledRun p c b u q v j)).1=residualStep b q (residualRun b q j)
    unfold controlledStep residualStep
    rw [← ih]
    split <;> rfl

theorem controlled_until (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u : C) (q : Q) (hq : 𝟘<q) (v : V p) (j : TreeN) (hj : L j (stop b q hq)) :
    controlledRun p c b u q v j=(rationalSurvival b j,CNNA.SixArm.path p c b u v j) := by
  induction j with
  | nil => rfl
  | cons d j ih =>
    cases d
    have hle := TreeN.le_trans (TreeN.le_succ j) hj
    have hlt := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self j) hj
    have hp : q<rationalSurvival b j := TreeR.lt_of_ofQ_lt (by rw [survival_read]; exact stop_before b q hq j hlt)
    change controlledStep p c b u q (controlledRun p c b u q v j)=_
    rw [ih hle,controlledStep,ite_eq_right (fun h => TOField.not_lt_of_le h hp)]
    rfl

theorem controlled_stays (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u : C) (q : Q) (hq : 𝟘<q) (v : V p) (d : TreeN) :
    controlledRun p c b u q v (stop b q hq+d)=controlledRun p c b u q v (stop b q hq) := by
  have hp : (controlledRun p c b u q v (stop b q hq)).1≤q := by
    rw [controlled_fst]
    exact run_stop_hit b q hq
  induction d with
  | nil =>
    change controlledRun p c b u q v (stop b q hq+o)=_
    rw [TreeN.add_zero]
  | cons c d ih =>
    cases c
    change controlledRun p c b u q v (stop b q hq+s d)=_
    rw [TreeN.add_succ]
    change controlledStep p c b u q (controlledRun p c b u q v (stop b q hq+d))=_
    rw [ih,controlledStep,ite_eq_left hp]

theorem controlled_active (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u : C) (q : Q) (hq : 𝟘<q) (v : V p) (j : TreeN) :
    q<(controlledRun p c b u q v j).1 ↔ Lt j (stop b q hq) := by
  rw [controlled_fst]
  exact run_active_iff b q hq j

theorem controlled_ledger_read (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN)
    (u v : C) (hu : r173RotationUnit u) (hv : r173RotationUnit v) (q : Q) (hq : 𝟘<q)
    (j : TreeN) (hj : L j (stop b q hq)) :
    let w := (controlledRun p c b u q (CNNA.SixArm.prepare p c v) j).2
    ofQ (controlledRun p c b u q (CNNA.SixArm.prepare p c v) j).1 =
    𝟙 + -(CNNA.JointStep.tally CNNA.JointStep.plus j (CNNA.SixArm.tape p c w) +
            CNNA.JointStep.tally CNNA.JointStep.minus j (CNNA.SixArm.tape p c w)) := by
  rw [controlled_until p c b u q hq _ j hj]
  dsimp only
  rw [survival_read]
  have h := actual_residual_read p c b u v hu hv j
  unfold residualRead CNNA.SixArm.score at h
  exact h.symm

def matchedControlledStep (i : Bool) (z : CSeq Q × CSeq Q) (hz : r173RotationUnit (value z))
    (hs : 𝟘≤ground i (value z) (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u : C) : Q × V p → Q × V p :=
  controlledStep p c b u (target (survivalTargetName i z hz hs) b)

def matchedControlledRun (i : Bool) (z : CSeq Q × CSeq Q) (hz : r173RotationUnit (value z))
    (hs : 𝟘≤ground i (value z) (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u : C) (v : V p) : TreeN → Q × V p
  | [] => (𝟙,v)
  | _::n => matchedControlledStep i z hz hs p c b u (matchedControlledRun i z hz hs p c b u v n)

theorem matched_controlled_eq (i : Bool) (z : CSeq Q × CSeq Q) (hz : r173RotationUnit (value z))
    (hs : 𝟘≤ground i (value z) (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u : C) (v : V p) (j : TreeN) :
    matchedControlledRun i z hz hs p c b u v j =
      controlledRun p c b u (target (survivalTargetName i z hz hs) b) v j := by
  induction j with
  | nil => rfl
  | cons d j ih =>
    cases d
    change matchedControlledStep i z hz hs p c b u (matchedControlledRun i z hz hs p c b u v j)=_
    rw [ih]
    rfl

theorem matched_controlled_active (i : Bool) (z : CSeq Q × CSeq Q) (hz : r173RotationUnit (value z))
    (hs : 𝟘≤ground i (value z) (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u : C) (v : V p) (j : TreeN) :
    target (survivalTargetName i z hz hs) b < (matchedControlledRun i z hz hs p c b u v j).1 ↔
      Lt j (matchedStop i z hz hs b) := by
  rw [matched_controlled_eq]
  exact controlled_active p c b u _ (target_interval (survivalTargetName i z hz hs) b).1 v j

theorem matched_controlled_native_until (i : Bool) (z : CSeq Q × CSeq Q) (hz : r173RotationUnit (value z))
    (hs : 𝟘≤ground i (value z) (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u : C) (v : V p) (j : TreeN) (hj : L j (matchedStop i z hz hs b)) :
    matchedControlledRun i z hz hs p c b u v j=(rationalSurvival b j,CNNA.SixArm.path p c b u v j) := by
  rw [matched_controlled_eq]
  exact controlled_until p c b u _ (target_interval (survivalTargetName i z hz hs) b).1 v j hj

theorem matched_controlled_stays (i : Bool) (z : CSeq Q × CSeq Q) (hz : r173RotationUnit (value z))
    (hs : 𝟘≤ground i (value z) (s o)) (p : OmegaNode o) (c : CNNA.SixArm.Site)
    (b : TreeN) (u : C) (v : V p) (d : TreeN) :
    matchedControlledRun i z hz hs p c b u v (matchedStop i z hz hs b+d)=
      matchedControlledRun i z hz hs p c b u v (matchedStop i z hz hs b) := by
  rw [matched_controlled_eq,matched_controlled_eq]
  exact controlled_stays p c b u _ (target_interval (survivalTargetName i z hz hs) b).1 v d

end CNNA.PhysicalOutletLatch
