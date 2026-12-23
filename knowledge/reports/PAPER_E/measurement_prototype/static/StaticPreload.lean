import StaticControl

/-!
For static input one threshold per two packets is fixed. With pre-existing
balances, classify all records allowed by the same maximal-output rule.
The proof extracts a decision at the half-price cut from an actual
integer readout. It does not decide the order of arbitrary reals.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.PortBridge CNNA.PaperETemporal CNNA.LocalGate
namespace CNNA.PaperEStatic

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "num" => (TreeR.natR : TreeN → F)

def loaded (p : N) (a : F) (i : Bool) (age : TreeN → TreeN) (x : F) :=
  fun k => stock p a i age k + x

def shiftedPairs (n : TreeN) := pairs (s n)

private theorem drop_right {x y t : F} (h : x+t < y+t) : x < y := by
  have hh := TreeR.add_lt_add_right (-t) h
  rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at hh
  exact hh

private theorem half_cut (p : N) (a : F) (i : Bool) (age A : TreeN → TreeN)
    (ha : 𝟘 < a*a) (x : F) (hx : Band (price a) x)
    (h : Maximal (price a) (loaded p a i age x) A) :
    x < packet a ∨ packet a ≤ x := by
  obtain ⟨r,hr⟩ := h u
  change Spec (price a) (stock p a i age (s o) + x) (A u) r at hr
  rw [stock_step,show stock p a i age o = 𝟘 from rfl,zero_add,add_comm (packet a)] at hr
  have hz : Spec (price a) x o x := by
    refine ⟨?_,hx⟩
    rw [show num o = 𝟘 from rfl,zero_mul,zero_add]
  have hw := TreeR.add_le_add_right (packet a) (TreeR.le_of_lt (packet_pos ha))
  rw [zero_add] at hw
  have e := hr.1
  rcases increments (price_pos ha) rfl ⟨TreeR.le_of_lt (packet_pos ha),hw⟩ hz hr with h0|h1
  · rw [h0,show num o = 𝟘 from rfl,zero_mul,zero_add] at e
    exact Or.inl (drop_right (show x+packet a < packet a+packet a by rw [← e]; exact hr.2.2))
  · rw [h1,TreeN.zero_add,TreeR.natR_one,one_mul,price,add_right_comm] at e
    have hv := TreeR.add_le_add_left (packet a) hr.2.1
    rw [add_zero,add_right_cancel e] at hv
    exact Or.inr hv

theorem preload_classification (p : N) (a : F) (i : Bool) (age A : TreeN → TreeN)
    (ha : 𝟘 < a*a) (x : F) (hx : Band (price a) x) :
    Maximal (price a) (loaded p a i age x) A ↔
      (x < packet a ∧ A = pairs) ∨ (packet a ≤ x ∧ A = shiftedPairs) := by
  have low (hl : x < packet a) (n b : TreeN) :
      (∃ r, Spec (price a) (loaded p a i age x n) b r) ↔ b = pairs n :=
    partial_iff p a i age ha x ⟨hx.1,hl⟩ n b
  have high (hh : packet a ≤ x) (n b : TreeN) :
      (∃ r, Spec (price a) (loaded p a i age x n) b r) ↔ b = shiftedPairs n := by
    have h0 := TreeR.add_le_add_right (-(packet a)) hh
    rw [add_neg_cancel] at h0
    have h1 := TreeR.add_lt_add_right (-(packet a)) hx.2
    rw [price,add_assoc,add_neg_cancel,add_zero] at h1
    have he := partial_iff p a i age ha (x+ -(packet a)) ⟨h0,h1⟩ (s n) b
    rw [stock_step,add_assoc,add_left_comm (packet a),add_neg_cancel,add_zero] at he
    exact he
  constructor
  · intro h
    rcases half_cut p a i age A ha x hx h with hl|hh
    · exact Or.inl ⟨hl,funext (fun n => (low hl n _).mp (h n))⟩
    · exact Or.inr ⟨hh,funext (fun n => (high hh n _).mp (h n))⟩
  · rintro (⟨hl,rfl⟩|⟨hh,rfl⟩) n
    · exact (low hl n _).mpr rfl
    · exact (high hh n _).mpr rfl

def mark (A : TreeN → TreeN) (n : TreeN) := A (s n) = s (A n)

def opposite (a x y : F) :=
  (x < packet a ∧ packet a ≤ y) ∨ (y < packet a ∧ packet a ≤ x)

private theorem stationary (m : TreeN) : ¬ m = s m := by
  intro he
  exact TreeN.not_lt_of_le (show TreeN.PathLE (s m) m from he ▸ TreeN.le_refl m)
    (TreeN.lt_succ_self m)

theorem alternating (n : TreeN) : FFDRPExactlyOne (mark pairs n) (mark shiftedPairs n) := by
  unfold mark shiftedPairs
  obtain ⟨m,he|he⟩ := parity n
  · rw [he,pairs_odd,pairs_even,show pairs (s (s (m+m))) = s m from congrArg s (pairs_even m)]
    exact Or.inr ⟨rfl,stationary m⟩
  · rw [he,← doubles,pairs_even,pairs_odd,pairs_odd]
    exact Or.inl ⟨rfl,stationary (s m)⟩

private theorem equal_test (P : Prop) : ¬ FFDRPExactlyOne P P := by
  rintro (⟨h,hh⟩|⟨h,hh⟩)
  · exact hh h
  · exact hh h

/-- A pointwise equivalence, valid even at block zero. An unbalanced
    initial half has to be supplied for exclusivity on the static train. -/
theorem preload_exclusive (p : N) (a : F) (ha : 𝟘 < a*a) (x y : F)
    (hx : Band (price a) x) (hy : Band (price a) y)
    (d e A B : TreeN → TreeN)
    (hA : Maximal (price a) (loaded p a false d x) A)
    (hB : Maximal (price a) (loaded p a true e y) B) (n : TreeN) :
    FFDRPExactlyOne (mark A n) (mark B n) ↔ opposite a x y := by
  rcases (preload_classification p a false d A ha x hx).mp hA with ⟨hl,rfl⟩|⟨hh,rfl⟩ <;>
    rcases (preload_classification p a true e B ha y hy).mp hB with ⟨gl,rfl⟩|⟨gh,rfl⟩
  · refine ⟨fun h => False.elim (equal_test _ h),?_⟩
    rintro (h|h)
    · exact False.elim (TreeR.not_lt_of_le h.2 gl)
    · exact False.elim (TreeR.not_lt_of_le h.2 hl)
  · exact ⟨fun _ => Or.inl ⟨hl,gh⟩,fun _ => alternating n⟩
  · refine ⟨fun _ => Or.inr ⟨gl,hh⟩,?_⟩
    intro _
    rcases alternating n with h|h
    · exact Or.inr h
    · exact Or.inl h
  · refine ⟨fun h => False.elim (equal_test _ h),?_⟩
    rintro (h|h)
    · exact False.elim (TreeR.not_lt_of_le hh h.1)
    · exact False.elim (TreeR.not_lt_of_le gh h.1)

end CNNA.PaperEStatic
