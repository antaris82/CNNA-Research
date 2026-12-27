import Phase3_0270.SingleArm

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.SingleArm

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
local notation "H" => c109Half
local notation "Z" => ofQ r162SevenQ
local notation "num" => (TreeR.natR : TreeN → F)
local notation "P" => omegaHaarCompletion_pair

open CNNA.LocalGate

structure Arm where
  size : F
  base : F
  value : F
  weight : F
  mark : F

def init (r : Triple) (m : F) : Arm :=
  ⟨calibrate r,first r,first r,r.1,m⟩

def advanceArm (z : Arm) : Arm :=
  let v := z.value + z.weight + -(H*z.size)
  ⟨z.size,z.base,v,z.weight + -(ofQ quarterQ*(Z*v)),-z.mark⟩

def restart (r : Triple) (x : C) (m : F) : Arm :=
  advanceArm ⟨calibrate r,first r,following x,x.2,-m⟩

def iterate (z : Arm) : TreeN → Arm
  | [] => z
  | _::n => advanceArm (iterate z n)

def markerRead (p : N) (q : C) (k : TreeN) :=
  P p (SyncOmega.marker p) (journey p q k)

def actual (p : N) (q : C) (i : Bool) (k : TreeN) : Arm :=
  ⟨capacity q,valueAt i q o,valueAt i q k,weightAt i q k,markerRead p q k⟩

theorem marker_eq (p : N) (q : C) (k : TreeN) :
    markerRead p q k = SyncOmega.sign k := SyncOmega.signed_run p q.1 q.2 k

theorem value_step (q : C) (i : Bool) (k : TreeN) :
    valueAt i q k + weightAt i q k + -(H*capacity q) = valueAt i q (s k) := by
  have hc : capacity (turn q k) = capacity q := congrArg (fun z : F => H*z) (turn_norm q k)
  rw [valueAt,weightAt,local_change,hc,valueAt,turn_succ,increment,add_left_comm (potentialAt i (turn q k)),
    add_left_comm (potentialAt i (turn q k)),add_neg_cancel,add_zero,add_right_comm,add_neg_cancel,zero_add]

private theorem quarter (x : F) : ofQ quarterQ * four x = x := by
  rw [four,left_distrib,← right_distrib,← ofQ_add,quarter_double,halfR_agree,half_cancel]

theorem weight_step (q : C) (i : Bool) (k : TreeN) :
    weightAt i q k + -(ofQ quarterQ * (Z * valueAt i q (s k))) = weightAt i q (s k) := by
  rw [next_value,quarter,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem induced (p : N) (q : C) (i : Bool) (k : TreeN) :
    advanceArm (actual p q i k) = actual p q i (s k) := by
  dsimp only [actual,advanceArm]
  rw [value_step,weight_step,marker_eq,marker_eq]
  rfl

theorem init_exact (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) :
    init (window p q i hold o) (markerRead p q o) = actual p q i o := by
  rw [init,calibrated,first_eq,actual]
  change Arm.mk _ _ _ (row p q i o (hold o)) _ = _
  rw [row_eq]

theorem predict (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN) :
    iterate (init (window p q i hold o) (markerRead p q o)) k = actual p q i k := by
  induction k with
  | nil => exact init_exact p q i hold
  | cons d k ih =>
    cases d
    change advanceArm (iterate _ k) = actual p q i (s k)
    rw [ih,induced]

theorem restart_eq (p : N) (q : C) (i : Bool) (h r : TreeN → TreeN) (k : TreeN) :
    restart (window p q i h o) (twoRows p q i r k) (markerRead p q (s (s k))) =
      actual p q i (s (s k)) := by
  rw [restart,calibrated,first_eq,following_eq,← induced p q i (s k)]
  have hm : -markerRead p q (s (s k)) = markerRead p q (s k) := by
    rw [marker_eq,marker_eq]
    exact neg_neg _
  have hx : (twoRows p q i r k).2 = weightAt i q (s k) := row_eq _ _ _ _ _
  rw [hx,hm]
  rfl

def phaseOf (z : Arm) : F := ofQ quarterQ*(𝟙 + -z.mark)
def offset (z : Arm) : F := phaseOf z*z.size + (z.value + -z.base)

def Block (z : Arm) : Prop :=
  ∃ b l h l' h', Tick (phaseOf z) b ∧ Small l h ∧ Small l' h' ∧
    Fits z.size (offset z) l h ∧ Fits z.size (offset (advanceArm z)) l' h' ∧
    b+h'+l=h+l'+u

def EarlyContact (z : Arm) : Prop :=
  ∃ l h, Small l h ∧ Fits z.size (offset z) l h ∧
    z.size ≤ offset z + num l*z.size + -(num h*z.size) + ofQ earlyQ * z.weight

def Detected (z : Arm) (e l : Bool) : Prop :=
  (e = true ∧ EarlyContact z) ∨ (l = true ∧ Block z ∧ ¬EarlyContact z)

theorem phase_actual (p : N) (q : C) (i : Bool) (k : TreeN) :
    phaseOf (actual p q i k) = ParityHit.phase k := by
  dsimp only [phaseOf,actual]
  rw [marker_eq,SyncOmega.sign_phase]

theorem offset_actual (p : N) (q : C) (i : Bool) (k : TreeN) :
    offset (actual p q i k) = offsetRead p q i k := by
  rw [offset,phase_actual,offset_eq]
  dsimp only [actual,valueAt,increment]
  rw [turn_zero]

theorem block_iff (p : N) (q : C) (i : Bool) (k : TreeN) :
    Block (actual p q i k) ↔ fires p q i k := by
  rw [Block,phase_actual,induced,offset_actual,offset_actual,signal_form]
  rfl

theorem early_iff (p : N) (q : C) (i : Bool) (k : TreeN) :
    EarlyContact (actual p q i k) ↔ EarlyVisible p i (journey p q o) (journey p q k) := by
  rw [EarlyContact,offset_actual]
  unfold EarlyVisible
  dsimp only
  rw [read_journey,turn_zero,read_journey]
  rfl

theorem detected_iff (p : N) (q : C) (i : Bool) (k : TreeN) (e l : Bool) :
    Detected (actual p q i k) e l ↔
      VisibleGate p i (journey p q o) (journey p q k) e l := by
  rw [Detected,block_iff,early_iff]
  rfl

theorem local_decision (p : N) (q : C) (i : Bool) (h r : TreeN → TreeN) (k : TreeN) (e l : Bool) :
    let a := restart (window p q i h o) (twoRows p q i r (s k)) (markerRead p q (s (s (s k))))
    (Block a ↔ fires p q i (s (s (s k)))) ∧
    (EarlyContact a ↔ EarlyVisible p i (journey p q o) (journey p q (s (s (s k))))) ∧
    (Detected a e l ↔ VisibleGate p i (journey p q o) (journey p q (s (s (s k)))) e l) := by
  dsimp only
  rw [restart_eq]
  exact ⟨block_iff _ _ _ _,early_iff _ _ _ _,detected_iff _ _ _ _ _ _⟩

theorem predicted_gate (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN) (e l : Bool) :
    Detected (iterate (init (window p q i hold o) (markerRead p q o)) k) e l ↔
    VisibleGate p i (journey p q o) (journey p q k) e l := by
  rw [predict,detected_iff]

theorem finite_protocol (p : N) (w : TreeN → TreeN) (hw : CNNA.PaperFOutletLimit.LongWindow w)
    (n : TreeN) :
    ∃ K, ∀ j, TreeN.PathLE K j →
      let q := launch p w j
      Instrument p q n ∧ ∀ i hold k, TreeN.PathLE k (s n) → ∀ e l,
      Detected (iterate (init (window p q i hold o) (markerRead p q o)) k) e l ↔
        GateLedger.selected (feed i) k e l = true := by
  obtain ⟨K,hK⟩ := long_instrument p w hw n
  refine ⟨K,fun j hj => ⟨hK j hj,?_⟩⟩
  intro i hold k hk e l
  exact (predicted_gate _ _ _ _ _ _ _).trans (visible_gate_iff _ _ _ (hK j hj).2.1 k hk i e l)

end CNNA.PaperEPrototype.SingleArm
