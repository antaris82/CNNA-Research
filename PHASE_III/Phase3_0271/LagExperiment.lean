import Phase3_0271.LagCoding
import Phase3_0270.LagFloor
import Phase3_0271.LagArc

/-!
Interpretation of the indicator and its finite sums in the actual prototype.

The post-silent pulse indexed by k uses the detector block s k. We count *ordered*
pairs, with B first and A lag blocks later. Quantifiers matter: the ideal port
gives one whole infinite word. For a cubic-window launch we get a common
refinement threshold for every pair in a prescribed finite range. No refinement
uniform over the infinite word follows here.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge
open CNNA.PaperEPrototype CNNA.PaperELagCoding CNNA.PaperFOutletLimit

namespace CNNA.PaperELag

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

/-- A finite Boolean record computed from the port counters. -/
def mark (l k : TreeN) : Bool :=
  decide (pulse weight (k+l) = u ∧ pulse counterWeight k = u)

theorem event_value (l k : TreeN) : event l k = bit (mark l k) := by
  have hn : o ≠ u := fun h => nomatch h
  unfold event mark
  rcases pulse_pair apparatus.out (k+l) with ⟨a,_⟩|⟨a,_⟩ <;>
    rcases pulse_pair apparatus.out k with ⟨_,b⟩|⟨_,b⟩ <;>
    rw [a,b] <;> simp only [hn,and_true,and_false,
      decide_true,decide_false,TreeR.natR_one,show num o = 𝟘 from rfl,zero_mul,mul_zero,
      one_mul,bit_zero,bit_one]

theorem event_bdd (l : TreeN) : Bdd (event l) := by
  intro k
  rw [event_value]
  cases mark l k with
  | false => exact ⟨TreeR.le_refl _,TreeR.le_of_lt TreeR.zero_lt_one⟩
  | true => exact ⟨TreeR.le_of_lt TreeR.zero_lt_one,TreeR.le_refl _⟩

theorem zero_lag (k : TreeN) : event o k = 𝟘 := by
  rw [event,TreeN.add_zero]
  rcases pulse_pair apparatus.out k with ⟨_,h⟩|⟨h,_⟩
  · rw [h,show num o = 𝟘 from rfl,zero_mul]
  · rw [h,show num o = 𝟘 from rfl,mul_zero]

theorem event_mark (l k : TreeN) : event l k = 𝟙 ↔ mark l k = true := by
  rw [event_value]
  cases mark l k with
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | false =>
    constructor
    · intro he
      have hh : (𝟘:F)<𝟙 := TreeR.zero_lt_one
      rw [bit_zero] at he
      rw [he] at hh
      exact False.elim (TreeR.lt_irrefl _ hh)
    · intro h
      cases h

theorem trace_event (p : N) (q : C) (n l k : TreeN) (ht : Trace p q n)
    (hk : L (k+l) n) :
    event l k = 𝟙 ↔ fires p q false (s (k+l)) ∧ fires p q true (s k) := by
  rw [coincidence p q n ht _ _ hk (TreeN.le_trans (TreeN.le_add k l) hk),
    event_mark,mark,decide_eq_true_iff]

theorem event_iff (p : N) (l k : TreeN) :
    event l k = 𝟙 ↔ fires p ideal false (s (k+l)) ∧ fires p ideal true (s k) :=
  trace_event p ideal _ l k (limit_prototype p (k+l)) (TreeN.le_refl _)

theorem event_cubic (p : N) (n l : TreeN) :
    ∃ K, ∀ j, L K j → ∀ k, L k n →
      (event l k = 𝟙 ↔ fires p (launch p cubicWindow j) false (s (k+l)) ∧
        fires p (launch p cubicWindow j) true (s k)) := by
  obtain ⟨K,hK⟩ := cubic_prototype p (n+l)
  exact ⟨K,fun j hj k hk => trace_event p _ _ l k (hK j hj)
    (TreeN.add_le_add_right l hk)⟩

/-- Count a Boolean record over [0,n). A positive lag requires readout beyond the
last B index; no tail samples are silently filled with zeros. -/
def countMarks (m : TreeN → Bool) : TreeN → TreeN
  | [] => o
  | _::n => if m n then s (countMarks m n) else countMarks m n

def Observed (p : N) (q : C) (l n : TreeN) (m : TreeN → Bool) : Prop :=
  ∀ k, TreeN.PathLT k n →
    (m k = true ↔ fires p q false (s (k+l)) ∧ fires p q true (s k))

theorem total_marks (l n : TreeN) (m : TreeN → Bool)
    (h : ∀ k, TreeN.PathLT k n → (event l k = 𝟙 ↔ m k = true)) :
    total (event l) n = num (countMarks m n) := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    have hh := ih (fun k hk => h k (TreeN.lt_of_lt_of_le hk (TreeN.le_succ n)))
    have hx := (event_mark l n).symm.trans (h n (TreeN.lt_succ_self n))
    change total (event l) (s n) = num (if m n then s (countMarks m n) else countMarks m n)
    rw [total_next,hh,event_value]
    cases he : m n with
    | true =>
      rw [hx.mpr he,bit_one]
      exact (next_num _).symm
    | false =>
      rw [Bool.eq_false_iff.mpr (fun hm => Bool.eq_false_iff.mp he (hx.mp hm)),bit_zero,add_zero]
      rfl

theorem total_ideal (p : N) (l n : TreeN) (m : TreeN → Bool) (h : Observed p ideal l n m) :
    total (event l) n = num (countMarks m n) :=
  total_marks l n m (fun k hk => (event_iff p l k).trans (h k hk).symm)

/-- One refinement works for every lag up to Lmax, every starting index below n,
and every Boolean coding of the observed events. -/
theorem finite_cubic (p : N) (n Lmax : TreeN) :
    ∃ K, ∀ j, L K j → ∀ l, L l Lmax →
      Observed p (launch p cubicWindow j) l n (mark l) ∧
      ∀ m, Observed p (launch p cubicWindow j) l n m →
        total (event l) n = num (countMarks m n) ∧
        average (event l) n = ofQ (Wired.binv n) * num (countMarks m n) := by
  obtain ⟨K,hK⟩ := cubic_prototype p (n+Lmax)
  refine ⟨K,fun j hj l hl => ?_⟩
  have he (k : TreeN) (hk : TreeN.PathLT k n) :=
    trace_event p _ _ l k (hK j hj) (TreeN.le_trans
      (TreeN.add_le_add_right l (TreeN.le_of_lt hk)) (TreeN.add_le_add_left n hl))
  refine ⟨fun k hk => (event_mark l k).symm.trans (he k hk),?_⟩
  intro m hm
  have ht := total_marks l n m (fun k hk => (he k hk).trans (hm k hk).symm)
  exact ⟨ht,by rw [average,ht]⟩

end CNNA.PaperELag
