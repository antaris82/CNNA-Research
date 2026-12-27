import Phase3_0271.WriterRoute
import Phase3_0271.TrainLag

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperETrain CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
open CNNA.PaperEFront CNNA.SixArm CNNA.PaperELag CNNA.PaperELagCoding CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.IntrinsicCounter
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "num" => (TreeR.natR : TreeN → F)
local notation "U" => r173RotationOne
local notation "G" => ffDRPRecordGain apparatus u
local notation "L" => TreeN.PathLE

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def sumAt (x : TreeN → F) : TreeN → F
  | [] => 𝟘
  | _::t => dose (x (s t)) + sumAt x t

def bill (q : C) (x : TreeN → F) (a k m : TreeN) : Prop :=
  ∃ r, LocalGate.Spec (CNNA.PaperEScreen.total q) (sumAt x (tick k + a)) m r

def markAt (q : C) (x : TreeN → F) (a k : TreeN) : Prop :=
  ∃ m, bill q x a k m ∧ bill q x a (s k) (m+u)

variable {p : N} {c : Site} {q : C} {T : H p → H p}
  {n a : TreeN} {j w : Z} {i : Bool}

theorem first_at (h : matchesAt p c q n T j w i a)
    (hn : L u n) (hp : 𝟘 < deposit i q) :
    let x := out p c q n T j w i
    (∀ t, TreeN.PathLT t (arrival a) → x t = 𝟘) ∧ x (arrival a) ≠ 𝟘 := by
  obtain ⟨hl,hr⟩ := first_contact p q hn i hp a
  dsimp only
  constructor
  · intro t ht
    rw [h t,← packet_sample]
    exact hl t ht
  · rw [h _,← packet_sample]
    exact hr

theorem integral (h : matchesAt p c q n T j w i a) (t : TreeN) :
    sumAt (out p c q n T j w i) t = integrate p q n i a t := by
  induction t with
  | nil => rfl
  | cons d t ih =>
    rw [sumAt,integrate,h _,ih]

theorem calibrated_value (h : matchesAt p c q n T j w i a) {k : TreeN}
    (hk : L (s k) n) (e : Bool) :
    sumAt (out p c q n T j w i) (contact k e+a) = (G+G)*crossing q i e k := by
  rw [integral h,read_crossing p q hk]

theorem identical (h : matchesAt p c q n T j w i a) (k : TreeN) :
    markAt q (out p c q n T j w i) a k ↔ signal p q n a i k := by
  simp only [markAt,bill,integral h,CNNA.PaperETrain.signal,payable]

def paired (p : N) (c : Site) (q : C) (n : TreeN) (T : H p → H p)
    (j : Z) (r a b l k : TreeN) : Prop :=
  markAt q (out p c q n T j (-zN r) false) a (s (k+l)) ∧
  markAt q (out p c q n T j (zN r) true) b (s k)

theorem corrected (ht : Trace p q n) {m d : TreeN}
    (h : stations (p := p) (c := c) q (s (s n)) T m d)
    (l k : TreeN) (hk : L (k+l) n) :
    let test := paired p c q (s (s n)) T
    let r := m+d
    (test 𝟘 r r r l k ↔ mark l k = true) ∧
    (test (-zN d) r m (r+d) l k ↔ mark l k = true) := by
  obtain ⟨w,x,y,z⟩ := h
  dsimp only [paired]
  rw [identical w,identical x,identical y,identical z]
  exact ⟨coincidence p q ht _ _ _ _ hk,coincidence p q ht _ _ _ _ hk⟩

def atContacts (f : Z → F) (r a b k : TreeN) (e h : Bool) (Λ : Lorentz) (z : V) :=
  interval (frame Λ z (line (f (-zN r)) (num (contact k e+a))))
           (frame Λ z (line (f (zN r)) (num (contact k h+b))))

theorem reference_run (p : N) (c : Site) :
    ∃ T R : H p → H p, Native p c U U T R ∧
    ∀ (m : TreeN) (f : Z → F), Reference f m → ∀ (n : TreeN) (q : C),
    let r := m+spool
    let test := paired p c q (s (s n)) T
    stations (p := p) (c := c) q (s (s n)) T m spool ∧
    (∀ k, L k n → ∀ (e h : Bool) (Λ : Lorentz) (z : V),
      atContacts f r r r (s k) e h Λ z < 𝟘 ∧
      𝟘 < atContacts f r m (r+spool) (s k) e h Λ z) ∧
    (Trace p q n → ∀ l k, L (k+l) n →
      (test 𝟘 r r r l k ↔ mark l k = true) ∧
      (test (-zN spool) r m (r+spool) l k ↔ mark l k = true)) := by
  obtain ⟨T,R,hh,w⟩ := prototype p c
  refine ⟨T,R,hh,?_⟩
  intro m f h n q
  have hw := w q (s (s n)) m spool
  refine ⟨hw,?_,fun ht => corrected ht hw⟩
  intro k _ e g Λ z
  simp only [atContacts,natR_add (contact _ _) _]
  exact all_slots h _ e g Λ z

def offsetBlocks := ten+ten+s (s (s (s u)))

theorem uncorrected (k m : TreeN) (e : Bool) :
    contact (offsetBlocks+k) e + m = contact k e + ((m+spool)+spool) := by
  have plus (t : TreeN) : tick (t+k) = tick t + tick k := by
    induction t with
    | nil => rfl
    | cons d t ih =>
      cases d
      change tick (s t+k) = tick (s t)+tick k
      simp only [TreeN.succ_add,tick_step,ih]
  have h : contact (offsetBlocks+k) e = tick offsetBlocks + contact k e := by
    cases e
    · change tick (s (offsetBlocks+k)) = tick offsetBlocks + tick (s k)
      simp only [tick_step,plus,TreeN.add_succ]
    · change s (s (s (tick (offsetBlocks+k)))) = tick offsetBlocks + s (s (s (tick k)))
      rw [plus,TreeN.add_succ,TreeN.add_succ,TreeN.add_succ]
  rw [h,TreeN.add_comm (tick offsetBlocks),TreeN.add_assoc,TreeN.add_comm (tick offsetBlocks),
    TreeN.add_assoc m]
  rfl

end CNNA.PaperESpace
