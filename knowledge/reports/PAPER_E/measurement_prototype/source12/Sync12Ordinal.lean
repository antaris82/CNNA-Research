import Sync12Hold
import Prototype

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperESync

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT

variable (p : N) (h : TreeN → Bool)

def Accepted (k t : TreeN) := h t = true ∧ prior h t = k

def Unbounded := ∀ k, ∃ t, Lt k (prior h t)

theorem prior_mono {t v : TreeN} (ht : L t v) : L (prior h t) (prior h v) := by
  obtain ⟨j,rfl⟩ := (TreeN.le_iff_exists_add t v).1 ht
  clear ht
  rw [TreeN.add_comm]
  induction j with
  | nil => exact TreeN.le_refl _
  | cons c j ih =>
    cases c
    change L (prior h t) (prior h (s (j+t)))
    rw [prior_succ]
    cases he : h (j+t)
    · exact ih
    · exact TreeN.le_trans ih (TreeN.le_succ _)

theorem accepted_before {k t : TreeN} (ht : Lt k (prior h t)) :
    ∃ i, Lt i t ∧ Accepted h k i := by
  induction t with
  | nil => exact False.elim (TreeN.not_lt_zero k ht)
  | cons c t ih =>
    cases c
    change Lt k (prior h (s t)) at ht
    rw [prior_succ] at ht
    have old (he : Lt k (prior h t)) : ∃ i, Lt i (s t) ∧ Accepted h k i := by
      obtain ⟨i,hi,ha⟩ := ih he
      exact ⟨i,TreeN.lt_of_lt_of_le hi (TreeN.le_succ t),ha⟩
    cases he : h t
    · rw [he] at ht
      exact old ht
    · rw [he] at ht
      change Lt k (s (prior h t)) at ht
      rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ ht) with hh|hh
      · exact ⟨t,TreeN.lt_succ_self t,he,hh.symm⟩
      · exact old hh

theorem ordering {i j t v : TreeN} (hi : Accepted h i t) (hj : Accepted h j v) (lt : Lt t v) :
    Lt i j := by
  have hh := prior_mono h (TreeN.succ_le_of_lt lt)
  rw [prior_succ,hi.1,hi.2,hj.2] at hh
  exact TreeN.lt_of_succ_le hh

theorem unique {i t v : TreeN} (ht : Accepted h i t) (hv : Accepted h i v) : t=v := by
  rcases TreeN.lt_or_eq_or_gt t v with l|e|g
  · exact False.elim (TreeN.lt_irrefl _ (ordering h ht hv l))
  · exact e
  · exact False.elim (TreeN.lt_irrefl _ (ordering h hv ht g))

theorem available (hu : Unbounded h) (i : TreeN) : ∃ t, Accepted h i t := by
  obtain ⟨v,hv⟩ := hu i
  obtain ⟨t,_,ht⟩ := accepted_before h hv
  exact ⟨t,ht⟩

def marked (q : C) (t : TreeN) := drive p h (journey p q o) t

theorem marked_eq (q : C) (t : TreeN) : marked p h q t = journey p q (prior h t) := by
  rw [marked,driven]
  rfl

theorem per_event (q : C) {k t : TreeN} (ht : Accepted h k t) :
    marked p h q t = journey p q k ∧ marked p h q (s t) = journey p q (s k) ∧
    recover p (marked p h q t) = turn q k := by
  rw [marked_eq,marked_eq,prior_succ,ht.1,ht.2,read_journey]
  exact ⟨rfl,rfl,rfl⟩

theorem paused (q : C) {t : TreeN} (ht : h t = false) :
    marked p h q (s t) = marked p h q t ∧
    ∀ a, balance p h q a (s t) = balance p h q a t := by
  rw [marked_eq,marked_eq,prior_succ,ht]
  exact ⟨rfl,fun a => by rw [compressed,compressed,prior_succ,ht];rfl⟩

def found (q : C) (a : Bool) (k : TreeN) :=
  ∃ t, Accepted h k t ∧ Signal p a (marked p h q o) (marked p h q t)

theorem found_iff (q : C) (a : Bool) {k : TreeN} (enough : ∃ t, Accepted h k t) :
    found p h q a k ↔ fires p q a k := by
  have read (t : TreeN) (ht : Accepted h k t) :
      Signal p a (marked p h q o) (marked p h q t) ↔ fires p q a k := by
    rw [(per_event p h q ht).1]
    exact Iff.rfl
  constructor
  · rintro ⟨t,ht,he⟩
    exact (read t ht).mp he
  · obtain ⟨t,ht⟩ := enough
    exact fun he => ⟨t,ht,(read t ht).mpr he⟩

theorem ordinal_pulse (a : Bool) (k : TreeN) (hv : ∃ t, Accepted h (s k) t) :
    found p h ideal a (s k) ↔ pulse (feed a) k = u :=
  (found_iff p h ideal a hv).trans ((((limit_prototype p k).2.2 k (TreeN.le_refl k)).2 a).1)

end CNNA.PaperESync
