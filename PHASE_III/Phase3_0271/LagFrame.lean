import Phase3_0271.LagLimits
import Phase3_0271.ScreenMeter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperEPrototype CNNA.PaperELagCoding
open CNNA.PaperEScreen CNNA.IntrinsicCounter CNNA.PaperETemporal
open CNNA.PaperFOutletLimit CNNA.PaperELimit LocalStar.Rootless.PortBridge

namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "L" => TreeN.PathLE
local notation "G" => ffDRPRecordGain apparatus TreeN.one

abbrev Frames := Bool → TreeN → Lorentz
abbrev Ages := Bool → TreeN → TreeN

variable (p : N) (q : C) (Λ : Frames) (a : Ages)

def paid (i : Bool) (n m : TreeN) : Prop :=
  let Z := window p q (a i) n
  let f := Λ i n
  ∃ r, CNNA.LocalGate.Spec (CNNA.PaperEScreen.total q) (arm f i (f.run Z)) m r

def rise (i : Bool) (n : TreeN) : Prop :=
  ∃ m, paid p q Λ a i n m ∧ paid p q Λ a i (s n) (m+u)

theorem paid_iff (i : Bool) (n m : TreeN) (hp : 𝟘 < capacity q) (h : Stable q i n) :
    paid p q Λ a i n m ↔ m = pick i n := by
  constructor
  · rintro ⟨r,hr⟩
    exact (gate_unique p q (Λ i n) i (a i) hp n (pick i n) m (credit q i n) r h hr).1
  · intro hm
    rw [hm]
    exact ⟨(G+G)*credit q i n,gate_readout p q (Λ i n) i (a i) n _ _ h⟩

theorem rise_iff (i : Bool) (n : TreeN) (hp : 𝟘 < capacity q)
    (h : Stable q i n) (t : Stable q i (s n)) :
    rise p q Λ a i n ↔ fires p q i n := by
  rw [signal_iff p q i n hp h t]
  constructor
  · rintro ⟨m,hm,hs⟩
    rw [← (paid_iff p q Λ a i n m hp h).mp hm]
    exact ((paid_iff p q Λ a i (s n) _ hp t).mp hs).symm
  · intro he
    exact ⟨_,(paid_iff p q Λ a i n _ hp h).mpr rfl,(paid_iff p q Λ a i (s n) _ hp t).mpr he.symm⟩

theorem agreement (n k : TreeN) (ht : Trace p q n) (hk : L k n) (i : Bool) :
    rise p q Λ a i (s k) ↔ fires p q i (s k) := by
  have hh := ((ht.2.2 k hk).2 i).2
  exact rise_iff p q Λ a i _ ht.1 hh.1 hh.2.1

def pairAt (l k : TreeN) : Prop :=
  rise p q Λ a true (s k) ∧ rise p q Λ a false (s (k+l))

theorem frame_pair (l k : TreeN) :
    pairAt p ideal Λ a l k ↔ event l k = 𝟙 := by
  rw [pairAt,agreement p ideal Λ a k k (limit_prototype p k) (TreeN.le_refl k),
    agreement p ideal Λ a (k+l) (k+l) (limit_prototype p (k+l)) (TreeN.le_refl _),event_iff p l k]
  exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

theorem frame_limit (l : TreeN) (x : F) (h : Mean (event l) x)
    (m : TreeN → Bool) (hm : ∀ k, m k = true ↔ pairAt p ideal Λ a l k) :
    TreeR.ConvergesTo (measured m) x := by
  apply on_ideal p l x h
  intro n k _
  exact (hm k).trans ((frame_pair p Λ a l k).trans (event_iff p l k))

theorem frame_cubic (n maxLag : TreeN) :
    ∃ K, ∀ j, L K j → ∀ l, L l maxLag → ∀ k, L k n →
      ∀ Λ' a', pairAt p (launch p cubicWindow j) Λ' a' l k ↔ event l k = 𝟙 := by
  obtain ⟨K,hK⟩ := cubic_prototype p (n+maxLag)
  refine ⟨K,fun j hj l hl k hk Λ' a' => ?_⟩
  have ht := hK j hj
  have le := TreeN.le_trans (TreeN.add_le_add_right l hk) (TreeN.add_le_add_left n hl)
  have he := TreeN.le_trans hk (TreeN.le_add n maxLag)
  rw [pairAt,agreement _ _ Λ' a' _ k ht he,agreement _ _ Λ' a' _ (k+l) ht le,
    trace_event _ _ _ l k ht le]
  exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

theorem recorded_in_every_frame :
    (∀ l k, mark l k = true ↔ pairAt p ideal Λ a l k) ∧
    TreeR.ConvergesTo (measured (mark o)) 𝟘 ∧
    TreeR.ConvergesTo (measured (mark u)) C1 ∧
    TreeR.ConvergesTo (measured (mark TreeN.two)) C2 := by
  have t (l k : TreeN) : mark l k = true ↔ pairAt p ideal Λ a l k :=
    (event_mark l k).symm.trans (frame_pair p Λ a l k).symm
  exact ⟨t,frame_limit p Λ a o _ mean_zero _ (t o),frame_limit p Λ a u _ mean_one _ (t u),
    frame_limit p Λ a TreeN.two _ mean_two _ (t TreeN.two)⟩

end CNNA.PaperELag
