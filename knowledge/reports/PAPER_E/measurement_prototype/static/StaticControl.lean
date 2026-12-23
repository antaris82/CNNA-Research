import StaticRegister

/-!
Static equal split, empty balances. The floor is specified by the same
half-open interval as in the rotating protocol. It is solved here,
including exact endpoint ties; no irrationality premise is needed.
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

/-- This predicate constrains an arbitrary proposed record, before
    specifying its value. -/
def Maximal (T : F) (W : TreeN → F) (A : TreeN → TreeN) :=
  ∀ n, ∃ r, Spec T (W n) (A n) r

theorem doubles (m : TreeN) : s m + s m = s (s (m+m)) := by
  rw [TreeN.succ_add,TreeN.add_succ]

theorem parity (n : TreeN) : ∃ m, n=m+m ∨ n=s (m+m) := by
  induction n with
  | nil => exact ⟨o,Or.inl rfl⟩
  | cons d n ih =>
    cases d
    obtain ⟨m,he|he⟩ := ih
    · exact ⟨m,Or.inr (congrArg s he)⟩
    · exact ⟨s m,Or.inl ((congrArg s he).trans (doubles m).symm)⟩

def pairs : TreeN → TreeN
  | [] => o
  | [_] => o
  | _::_::n => s (pairs n)

theorem pairs_even (m : TreeN) : pairs (m+m) = m := by
  induction m with
  | nil => rfl
  | cons d m ih =>
    cases d
    change pairs (s m + s m) = s m
    rw [doubles]
    exact congrArg s ih

theorem pairs_odd (m : TreeN) : pairs (s (m+m)) = m := by
  induction m with
  | nil => rfl
  | cons d m ih =>
    cases d
    change pairs (s (s m + s m)) = s m
    rw [doubles]
    exact congrArg s ih

/-- Adding any partial write strictly smaller than the full per-arm
    packet never changes the boundary count. Includes zero. -/
theorem partial_iff (p : N) (a : F) (i : Bool) (age : TreeN → TreeN)
    (ha : 𝟘 < a*a) (x : F) (hx : Band (packet a) x) (n b : TreeN) :
    (∃ r, Spec (price a) (stock p a i age n + x) b r) ↔ b = pairs n := by
  have hb : ∃ r, Spec (price a) (stock p a i age n + x) (pairs n) r := by
    obtain ⟨m,he|he⟩ := parity n
    · rw [he,pairs_even,even_stock]
      have ht := TreeR.add_lt_add_right (packet a) (packet_pos ha)
      rw [zero_add] at ht
      exact ⟨x,rfl,hx.1,TreeR.lt_trans hx.2 ht⟩
    · rw [he,pairs_odd,stock_step,even_stock,add_assoc]
      have ht := TreeR.add_le_add_left (packet a) hx.1
      rw [add_zero] at ht
      exact ⟨packet a+x,rfl,TreeR.le_trans (TreeR.le_of_lt (packet_pos ha)) ht,
        by rw [add_comm (packet a) x]; exact TreeR.add_lt_add_right (packet a) hx.2⟩
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨t,ht⟩ := hb
    exact (unique (price_pos ha) hr ht).1
  · intro he
    rw [he]
    exact hb

theorem boundary_iff (p : N) (a : F) (i : Bool) (age : TreeN → TreeN)
    (ha : 𝟘 < a*a) (n b : TreeN) :
    (∃ r, Spec (price a) (stock p a i age n) b r) ↔ b = pairs n := by
  have he := partial_iff p a i age ha 𝟘 ⟨TreeR.le_refl _,packet_pos ha⟩ n b
  rw [add_zero] at he
  exact he

theorem early_iff (p : N) (a : F) (i : Bool) (age : TreeN → TreeN)
    (ha : 𝟘 < a*a) (n b : TreeN) :
    (∃ r, Spec (price a) (stock p a i age n + firstWrite p a i) b r) ↔ b = pairs n :=
  partial_iff p a i age ha _ ⟨TreeR.le_of_lt (first_small p a i ha).1,
    (first_small p a i ha).2⟩ n b

theorem readout (p : N) (a : F) (i : Bool) (age : TreeN → TreeN)
    (ha : 𝟘 < a*a) (A : TreeN → TreeN) :
    Maximal (price a) (stock p a i age) A ↔ A = pairs := by
  constructor
  · intro h
    funext n
    exact (boundary_iff p a i age ha n _).mp (h n)
  · rintro rfl n
    exact (boundary_iff p a i age ha n _).mpr rfl

/-- Number of double marks on the actual half-open prefix [0,n). -/
def jointCount (A B : TreeN → TreeN) : TreeN → TreeN
  | [] => o
  | _::n => jointCount A B n +
      if A (s n) = s (A n) ∧ B (s n) = s (B n) then u else o

private theorem next (m : TreeN) : pairs (s (s (m+m))) = s m :=
  congrArg s (pairs_even m)

theorem joint_prefix (n : TreeN) : jointCount pairs pairs n = pairs n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change jointCount pairs pairs n +
      (if pairs (s n)=s (pairs n) ∧ pairs (s n)=s (pairs n) then u else o) = pairs (s n)
    rw [ih]
    obtain ⟨m,he|he⟩ := parity n
    · have h : ¬ (m=s m ∧ m=s m) := by
        intro heq
        exact TreeN.not_lt_of_le (show TreeN.PathLE (s m) m from heq.1 ▸ TreeN.le_refl m) (TreeN.lt_succ_self m)
      rw [he,pairs_odd,pairs_even,ite_eq_right h,TreeN.add_zero]
    · rw [he,next,pairs_odd,ite_eq_left (And.intro rfl rfl),TreeN.add_one]

/-- At every even block both arms are silent. At every odd block both
    increment. The conclusion concerns separate fresh runs at each block,
    with arbitrary independent storage horizons. -/
theorem static_control (p : N) (a : F) (ha : 𝟘 < a*a)
    (d e A B : TreeN → TreeN)
    (hA : Maximal (price a) (stock p a false d) A)
    (hB : Maximal (price a) (stock p a true e) B) :
    A = B ∧ (∀ n, jointCount A B n = pairs n) ∧
    ∀ m, A (m+m) = m ∧ A (s (m+m)) = m ∧ A (s (s (m+m))) = s m := by
  rw [(readout p a false d ha A).mp hA,(readout p a true e ha B).mp hB]
  exact ⟨rfl,joint_prefix,fun m => ⟨pairs_even m,pairs_odd m,next m⟩⟩

end CNNA.PaperEStatic
