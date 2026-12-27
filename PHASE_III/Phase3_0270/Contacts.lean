import Phase3_0270.ContactLimit
import Phase3_0267.GateLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "num" => (TreeR.natR : TreeN → F)
open CNNA.IntrinsicCounter

def Early (q : C) (i : Bool) (k : TreeN) : Prop :=
  capacity q ≤ credit q i k + ofQ earlyQ * deposit i (turn q k)

def Accepted (p : N) (q : C) (i : Bool) (k : TreeN) (e l : Bool) : Prop :=
  (e = true ∧ Early q i k) ∨ (l = true ∧ fires p q i k ∧ ¬Early q i k)

private theorem step_bit (r w : Quad) : (countStep r w).1 = o ∨ (countStep r w).1 = u := by
  letI := decideGEOne (qadd r w)
  unfold countStep
  by_cases h : 𝟙 ≤ eval (qadd r w)
  · rw [ite_eq_left h]
    exact Or.inr rfl
  · rw [ite_eq_right h]
    exact Or.inl rfl

theorem early_iff (q : C) (i : Bool) (k : TreeN) (he : Mid q i k) :
    Early q i k ↔ GateLedger.mark (Substep.first (feed i) k).1 = true := by
  obtain ⟨r,h⟩ := he
  have hb : (book i true k).1 = pick i k + (Substep.first (feed i) k).1 := by
    rw [pick_run]
    rfl
  have eq := h.1
  rw [hb,TreeR.natR_add,right_distrib,add_assoc,earlyInput,← identity q i k,add_assoc] at eq
  have hh := add_left_cancel eq
  unfold Early
  rw [← hh]
  have hi : (Substep.first (feed i) k).1 = o ∨ (Substep.first (feed i) k).1 = u :=
    step_bit _ _
  rcases hi with hi|hi
  · rw [hi,show num o = 𝟘 from rfl,zero_mul,zero_add]
    exact ⟨fun h0 => False.elim (TreeR.not_lt_of_le h0 h.2.2),fun ht => nomatch ht⟩
  · rw [hi,TreeR.natR_one,one_mul]
    have hl := TreeR.add_le_add_left (capacity q) h.2.1
    rw [add_zero] at hl
    exact ⟨fun _ => rfl,fun _ => hl⟩

private theorem late_mark {a b : TreeN} (h : a+b=o ∨ a+b=u) :
    (a+b=u ∧ ¬GateLedger.mark a=true) ↔ GateLedger.mark b=true := by
  rcases h with hz|ho
  · have hb := TreeN.eq_zero_of_add_eq_zero_right hz
    rw [hz,hb]
    exact ⟨(fun hc => nomatch hc.1),fun hc => nomatch hc⟩
  cases a with
  | nil =>
    change b=u at ho
    rw [ho]
    exact ⟨fun _ => rfl,fun _ => ⟨rfl,fun he => nomatch he⟩⟩
  | cons d a =>
    cases d
    have hz : a+b=o := TreeN.succ_injective ho
    rw [TreeN.eq_zero_of_add_eq_zero_right hz]
    exact ⟨fun hc => False.elim (hc.2 rfl),fun hc => nomatch hc⟩

theorem late_iff (p : N) (q : C) (i : Bool) (n : TreeN)
    (hp : 𝟘 < capacity q) (ha : Stable q i (s n)) (hb : Stable q i (s (s n)))
    (he : Mid q i (s n)) :
    fires p q i (s n) ∧ ¬Early q i (s n) ↔
      GateLedger.mark (Substep.second (feed i) (s n)).1 = true := by
  have hs : (Substep.first (feed i) (s n)).1 + (Substep.second (feed i) (s n)).1 =
      pulse (feed i) n := by
    change (refined (feed i) (s n)).1 = _
    cases i
    · exact congrArg Prod.fst (native_refinement apparatus.out (s n)).1
    · exact congrArg Prod.fst (native_refinement apparatus.out (s n)).2
  rw [pulse_iff p q i n hp ha hb,early_iff q i _ he,← hs]
  apply late_mark
  rw [hs]
  exact step_bit _ _

theorem accepted_iff (p : N) (q : C) (i : Bool) (n : TreeN) (e l : Bool)
    (hp : 𝟘 < capacity q) (ha : Stable q i (s n)) (hb : Stable q i (s (s n)))
    (he : Mid q i (s n)) :
    Accepted p q i (s n) e l ↔ GateLedger.selected (feed i) (s n) e l = true := by
  rw [Accepted,GateLedger.selected,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    late_iff p q i n hp ha hb he,early_iff q i _ he]

def EarlyVisible (p : N) (i : Bool) (x y : V p) : Prop :=
  let T := capacity (recover p x)
  let d := visible p i x y
  ∃ l h, Small l h ∧ LocalGate.Fits T d l h ∧
    T ≤ d + num l*T + -(num h*T) + ofQ earlyQ * deposit i (recover p y)

theorem early_visible (p : N) (q : C) (i : Bool) (k : TreeN)
    (hp : 𝟘 < capacity q) (ha : Stable q i k) :
    EarlyVisible p i (journey p q o) (journey p q k) ↔ Early q i k := by
  unfold EarlyVisible Early
  dsimp only
  rw [read_journey,turn_zero,read_journey]
  constructor
  · rintro ⟨l,h,hl,hr,he⟩
    have hc := (credit_read p q i k hp ha _).mpr ⟨l,h,hl,hr,rfl⟩
    rw [← hc]
    exact he
  · intro he
    obtain ⟨l,h,hl,hr,hc⟩ := (credit_read p q i k hp ha _).mp rfl
    rw [hc] at he
    exact ⟨l,h,hl,hr,he⟩

private theorem quiet_zero (i : Bool) :
    (Substep.first (feed i) o).1 = o ∧ (Substep.second (feed i) o).1 = o := by
  have he := (Substep.startup apparatus.out).2.1
  have hl := (Substep.startup apparatus.out).2.2.1
  cases i
  · exact ⟨TreeN.eq_zero_of_add_eq_zero_left he,TreeN.eq_zero_of_add_eq_zero_left hl⟩
  · exact ⟨TreeN.eq_zero_of_add_eq_zero_right he,TreeN.eq_zero_of_add_eq_zero_right hl⟩

def ContactTrace (p : N) (q : C) (n : TreeN) : Prop :=
  ∀ k, TreeN.PathLE k (s n) → ∀ i,
    (EarlyVisible p i (journey p q o) (journey p q k) ↔ Early q i k) ∧
    ∀ e l, Accepted p q i k e l ↔ GateLedger.selected (feed i) k e l = true

theorem contact_trace (p : N) (q : C) (n : TreeN) (ht : Trace p q n)
    (hm : ∀ k, TreeN.PathLE k (s n) → ∀ i, Mid q i k) : ContactTrace p q n := by
  intro k hk i
  have he := hm k hk i
  cases k with
  | nil =>
    refine ⟨early_visible p q i o ht.1 (blank q i ht.1),?_⟩
    intro e l
    change Accepted p q i o e l ↔ GateLedger.selected (feed i) o e l = true
    rw [Accepted,GateLedger.selected,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      early_iff q i o he,(quiet_zero i).1,(quiet_zero i).2]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · exact False.elim (ht.2.1 i h.2.1)
    · rintro (h|h)
      · exact Or.inl h
      · exact nomatch h.2
  | cons d k =>
    cases d
    have ha := ((ht.2.2 k (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hk))).2 i).2
    exact ⟨early_visible p q i (s k) ht.1 ha.1,fun e l =>
      accepted_iff p q i k e l ht.1 ha.1 ha.2.1 he⟩

def Joint (p : N) (q : C) (g : GateLedger.Gate) : Prop :=
  Accepted p q false g.a g.earlyA g.lateA ∧ Accepted p q true g.b g.earlyB g.lateB

theorem gate_trace (p : N) (q : C) (n : TreeN) (hc : ContactTrace p q n)
    (g : GateLedger.Gate) (ha : TreeN.PathLE g.a (s n)) (hb : TreeN.PathLE g.b (s n)) :
    Joint p q g ↔ GateLedger.signals g = true := by
  rw [Joint,GateLedger.signals,Bool.and_eq_true]
  exact and_congr ((hc _ ha false).2 _ _) ((hc _ hb true).2 _ _)

theorem gate_prototype (p : N) (w : TreeN → TreeN) (hw : CNNA.PaperFOutletLimit.LongWindow w)
    (n : TreeN) :
    ∃ K, ∀ j, TreeN.PathLE K j → ContactTrace p (launch p w j) n ∧
      ∀ g : GateLedger.Gate, TreeN.PathLE g.a (s n) → TreeN.PathLE g.b (s n) →
        (Joint p (launch p w j) g ↔ GateLedger.signals g = true) ∧
        (g.a = g.b → ¬Joint p (launch p w j) g) := by
  obtain ⟨K,hK⟩ := all_contacts_stable p w hw n
  refine ⟨K,?_⟩
  intro j hj
  obtain ⟨ht,hm⟩ := hK j hj
  have hc := contact_trace p _ n ht hm
  refine ⟨hc,?_⟩
  intro g ha hb
  have hg := gate_trace p _ n hc g ha hb
  refine ⟨hg,?_⟩
  intro he hx
  have hh := hg.mp hx
  rw [GateLedger.same_block apparatus.out g he] at hh
  cases hh

theorem isolated_contact (p : N) (q : C) (n : TreeN) (hc : ContactTrace p q n)
    (g : GateLedger.Gate) (ha : TreeN.PathLE g.a (s n)) (hb : TreeN.PathLE g.b (s n))
    (t : TreeN → F) (eA eB wA wB : F)
    (ht : GateLedger.Separated t ((eA+wA)+(eB+wB)))
    (hw : GateLedger.InWindow g t eA eB wA wB) : ¬Joint p q g := by
  intro h
  have hh := (gate_trace p _ _ hc g ha hb).mp h
  rw [GateLedger.isolated apparatus.out t g eA eB wA wB ht hw] at hh
  cases hh

def VisibleGate (p : N) (i : Bool) (x y : V p) (e l : Bool) : Prop :=
  (e = true ∧ EarlyVisible p i x y) ∨ (l = true ∧ Signal p i x y ∧ ¬EarlyVisible p i x y)

theorem visible_gate_iff (p : N) (q : C) (n : TreeN) (hc : ContactTrace p q n)
    (k : TreeN) (hk : TreeN.PathLE k (s n)) (i e l : Bool) :
    VisibleGate p i (journey p q o) (journey p q k) e l ↔
      GateLedger.selected (feed i) k e l = true := by
  rw [VisibleGate,(hc k hk i).1]
  exact (hc k hk i).2 e l

theorem visible_isolation (p : N) (q : C) (n : TreeN) (hc : ContactTrace p q n)
    (g : GateLedger.Gate) (ha : TreeN.PathLE g.a (s n)) (hb : TreeN.PathLE g.b (s n))
    (t : TreeN → F) (eA eB wA wB : F)
    (ht : GateLedger.Separated t ((eA+wA)+(eB+wB)))
    (hw : ∃ h x y : F,
      (VisibleGate p false (journey p q o) (journey p q g.a) g.earlyA g.lateA →
        GateLedger.Near x (t g.a) eA ∧ GateLedger.Near x h wA) ∧
      (VisibleGate p true (journey p q o) (journey p q g.b) g.earlyB g.lateB →
        GateLedger.Near y (t g.b) eB ∧ GateLedger.Near y h wB)) :
    ¬(VisibleGate p false (journey p q o) (journey p q g.a) g.earlyA g.lateA ∧
      VisibleGate p true (journey p q o) (journey p q g.b) g.earlyB g.lateB) := by
  obtain ⟨h,x,y,hl,hr⟩ := hw
  have fa := visible_gate_iff p q n hc g.a ha false g.earlyA g.lateA
  have fb := visible_gate_iff p q n hc g.b hb true g.earlyB g.lateB
  have he : GateLedger.InWindow g t eA eB wA wB :=
    ⟨h,x,y,fun ha' => hl (fa.mpr ha'),fun hb' => hr (fb.mpr hb')⟩
  rintro ⟨ha',hb'⟩
  have hh : GateLedger.signals g = true := (Bool.and_eq_true _ _).mpr ⟨fa.mp ha',fb.mp hb'⟩
  rw [GateLedger.isolated apparatus.out t g eA eB wA wB ht he] at hh
  cases hh

end CNNA.PaperEPrototype
