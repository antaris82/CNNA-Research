import BinaryTrace

open LocalStar LocalStar.Rootless CNNA.PaperETemporal CNNA.PaperELimit
open CNNA.PaperEPrototype
namespace CNNA.PaperEExact

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o

/-- Coincidence for two independently indexed contact masks, before any background. -/
def coincident (g : GateLedger.Gate) : Bool :=
  select (machine g.a) false g.earlyA g.lateA &&
  select (machine g.b) true g.earlyB g.lateB

theorem coincidence_ok (g : GateLedger.Gate) :
    coincident g = true ↔ GateLedger.signals g = true := by
  rw [coincident,GateLedger.signals,Bool.and_eq_true,Bool.and_eq_true,select_bit,select_bit]
  rfl

theorem joint_ideal (p : N) (g : GateLedger.Gate) :
    coincident g = true ↔ Joint p ideal g := by
  rw [coincident,Joint,Bool.and_eq_true,accept_bit p,accept_bit p]

theorem same_block_off (g : GateLedger.Gate) (h : g.a = g.b) : coincident g = false := by
  have t := coincidence_ok g
  rw [GateLedger.same_block PortBridge.apparatus.out g h] at t
  cases e : coincident g
  · rfl
  · exact nomatch t.mp e

/-- The gate bits coincide with tests of the existing initial and current Ω states. -/
theorem visible_ideal (p : N) (i : Bool) (k : TreeN) (e l : Bool) :
    select (machine k) i e l = true ↔
      VisibleGate p i (journey p ideal o) (journey p ideal k) e l := by
  have h := contact_trace p ideal k (limit_prototype p k) (fun j _ t => ideal_middle t j)
  exact (select_bit i k e l).trans (visible_gate_iff p ideal k h k (TreeN.le_succ k) i e l).symm

/-- For each fixed finite horizon, all selected contacts and coincidences also agree
with the sufficiently refined launch. No uniform bound over horizons is claimed. -/
theorem launch_window (p : N) (w : TreeN → TreeN) (hw : CNNA.PaperFOutletLimit.LongWindow w)
    (n : TreeN) :
    ∃ K, ∀ j, TreeN.PathLE K j →
      (∀ k, TreeN.PathLE k (s n) → ∀ i e l,
        select (machine k) i e l = true ↔
          VisibleGate p i (journey p (launch p w j) o) (journey p (launch p w j) k) e l) ∧
      (∀ g : GateLedger.Gate, TreeN.PathLE g.a (s n) → TreeN.PathLE g.b (s n) →
        (coincident g = true ↔ Joint p (launch p w j) g)) := by
  obtain ⟨K,hK⟩ := gate_prototype p w hw n
  refine ⟨K,?_⟩
  intro j hj
  obtain ⟨ht,hg⟩ := hK j hj
  constructor
  · intro k hk i e l
    exact (select_bit i k e l).trans (visible_gate_iff p _ n ht k hk i e l).symm
  · intro g ha hb
    exact (coincidence_ok g).trans (hg g ha hb).1.symm

end CNNA.PaperEExact
