import Init

namespace FirstEvent

def Exclusive (a b l r : Nat) : Prop :=
  (a ≤ l ∧ r < b) ∨ (b ≤ r ∧ l < a)

def Locked (l r s : Nat) : Prop :=
  r + s < l ∨ l + s < r

instance (l r s : Nat) : Decidable (Locked l r s) := by
  unfold Locked
  infer_instance

def Robust (l r s : Nat) : Prop :=
  (∀ i j : Nat, i + j = s → r + j < l + i) ∨
  (∀ i j : Nat, i + j = s → l + i < r + j)

theorem locked_iff_robust (l r s : Nat) :
    Locked l r s ↔ Robust l r s := by
  unfold Locked Robust
  constructor
  · intro h
    rcases h with hl | hr
    · left
      intro i j hsum
      omega
    · right
      intro i j hsum
      omega
  · intro h
    rcases h with hl | hr
    · left
      exact hl 0 s (Nat.zero_add s)
    · right
      exact hr s 0 (Nat.add_zero s)

theorem locked_iff_majority {B l r s : Nat} (h : l + r + s = B) :
    Locked l r s ↔ B < 2*l ∨ B < 2*r := by
  unfold Locked
  constructor <;> intro ha <;> rcases ha with h₁ | h₂
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem locked_iff_read {q l r s : Nat} (h : l + r + s + 1 = 2*q) :
    Locked l r s ↔ Exclusive q q l r := by
  unfold Locked Exclusive
  constructor <;> intro ha <;> rcases ha with h₁ | h₂
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem universal_read_iff {a b B : Nat} (ha : 0 < a) (hb : 0 < b) :
    (∀ l r : Nat, l + r = B → Exclusive a b l r) ↔ B + 1 = a + b := by
  unfold Exclusive
  constructor
  · intro h
    have hu : B < a + b := by
      by_cases hg : a + b ≤ B
      · have hk := h a (B - a) (by omega)
        omega
      · omega
    by_cases hn : B < a
    · have hk := h B 0 (Nat.add_zero B)
      omega
    · have hk := h (a - 1) (B - (a - 1)) (by omega)
      omega
  · intro h l r ht
    by_cases h₁ : a ≤ l
    · exact Or.inl ⟨h₁, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

theorem balanced_obstruction (q n : Nat) : ¬ Exclusive q q n n := by
  unfold Exclusive
  omega

theorem split_twice_obstruction (B q : Nat) :
    ∃ l r, l + r = 2*B ∧ ¬ Exclusive q q l r :=
  ⟨B, B, (Nat.two_mul B).symm, balanced_obstruction q B⟩

theorem scale_lock {l r s k : Nat} (hk : 0 < k) :
    Locked (k*l) (k*r) (k*s) ↔ Locked l r s := by
  unfold Locked
  have hmul (a b : Nat) : k*a < k*b ↔ a < b := by
    constructor
    · intro h
      exact Nat.lt_of_not_ge (fun hn => Nat.not_le_of_lt h (Nat.mul_le_mul_left k hn))
    · exact fun h => Nat.mul_lt_mul_of_pos_left h hk
  rw [← Nat.mul_add, ← Nat.mul_add, hmul, hmul]

structure Ledger (B : Nat) where
  left : Nat → Nat
  right : Nat → Nat
  rest : Nat → Nat
  balance : ∀ n, left n + right n + rest n = B
  keepL : ∀ n, left n ≤ left (n + 1)
  keepR : ∀ n, right n ≤ right (n + 1)

namespace Ledger

variable {B : Nat} (x : Ledger B)

def Stable (n : Nat) : Prop :=
  (∀ m, n ≤ m → x.right m + x.rest m < x.left m) ∨
  (∀ m, n ≤ m → x.left m + x.rest m < x.right m)

def Progress (D : Nat) : Prop :=
  ∀ n, 0 < x.rest n → x.rest (n + D) < x.rest n

theorem monotone {n m : Nat} (h : n ≤ m) :
    x.left n ≤ x.left m ∧ x.right n ≤ x.right m ∧ x.rest m ≤ x.rest n := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | @step i _ ih =>
    have hl := x.keepL i
    have hr := x.keepR i
    change x.left i ≤ x.left i.succ at hl
    change x.right i ≤ x.right i.succ at hr
    have h₀ := x.balance i
    have h₁ := x.balance i.succ
    exact ⟨Nat.le_trans ih.1 hl, Nat.le_trans ih.2.1 hr, by omega⟩

theorem stable_iff (n : Nat) :
    x.Stable n ↔ Locked (x.left n) (x.right n) (x.rest n) := by
  unfold Stable Locked
  constructor
  · intro h
    exact h.imp (fun hl => hl n (Nat.le_refl n)) (fun hr => hr n (Nat.le_refl n))
  · intro h
    have h₀ := x.balance n
    rcases h with hl | hr
    · left
      intro m hm
      have ha := x.monotone hm
      have h₁ := x.balance m
      omega
    · right
      intro m hm
      have ha := x.monotone hm
      have h₁ := x.balance m
      omega

theorem persistent_read {q n : Nat} (h : B + 1 = 2*q)
    (hlock : Locked (x.left n) (x.right n) (x.rest n)) :
    (∀ m, n ≤ m → q ≤ x.left m ∧ x.right m < q) ∨
    (∀ m, n ≤ m → q ≤ x.right m ∧ x.left m < q) := by
  rcases (x.stable_iff n).mpr hlock with hl | hr
  · left
    intro m hm
    have ha := hl m hm
    have hb := x.balance m
    exact ⟨by omega, by omega⟩
  · right
    intro m hm
    have ha := hr m hm
    have hb := x.balance m
    exact ⟨by omega, by omega⟩

theorem reserve_bound {D : Nat} (hp : x.Progress D) (n k : Nat) :
    x.rest (n + k*D) + k ≤ x.rest n ∨ x.rest (n + k*D) = 0 := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact Or.inl (Nat.le_refl _)
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc n (k*D) D]
    by_cases he : x.rest (n + k*D) = 0
    · have hm := x.monotone (Nat.le_add_right (n + k*D) D)
      exact Or.inr (by omega)
    · have hh := hp (n + k*D) (by omega)
      exact Or.inl (by omega)

theorem drains {D : Nat} (hp : x.Progress D) (n : Nat) :
    x.rest (n + x.rest n * D) = 0 := by
  have hh := x.reserve_bound hp n (x.rest n)
  omega

theorem drained_lock_iff {n : Nat} (h : x.rest n = 0) :
    Locked (x.left n) (x.right n) (x.rest n) ↔ x.left n ≠ x.right n := by
  unfold Locked
  rw [h, Nat.add_zero, Nat.add_zero]
  constructor
  · intro hn
    rcases hn with hl | hr
    · exact Nat.ne_of_gt hl
    · exact Nat.ne_of_lt hr
  · intro hn
    by_cases hlt : x.left n < x.right n
    · exact Or.inr hlt
    · exact Or.inl (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hn))

theorem odd_lock {q n : Nat} (h : B + 1 = 2*q) (h₀ : x.rest n = 0) :
    Locked (x.left n) (x.right n) (x.rest n) := by
  have hh := x.balance n
  exact (x.drained_lock_iff h₀).mpr (by omega)

theorem symmetric_stall {q D : Nat} (h : B + 1 = 2*q)
    (hs : ∀ n, x.left n = x.right n) : ¬ x.Progress D := by
  intro hp
  have he := x.drains hp 0
  exact ((x.drained_lock_iff he).mp (x.odd_lock h he)) (hs _)

def scan : Nat → Nat
  | 0 => 0
  | k+1 =>
    let i := scan k
    if Locked (x.left i) (x.right i) (x.rest i) then i else k+1

theorem scan_spec (N : Nat) :
    x.scan N ≤ N ∧
    (∀ i, i < x.scan N → ¬ Locked (x.left i) (x.right i) (x.rest i)) ∧
    (x.scan N = N ∨ Locked (x.left (x.scan N)) (x.right (x.scan N)) (x.rest (x.scan N))) := by
  induction N with
  | zero =>
    rw [scan]
    exact ⟨Nat.le_refl _, fun i hi => False.elim (Nat.not_lt_zero i hi), Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    rw [scan]
    split
    · next h => exact ⟨Nat.le.step ha, hb, Or.inr h⟩
    · next h =>
      have he := hc.resolve_right h
      refine ⟨Nat.le_refl _, ?_, Or.inl rfl⟩
      intro i hi
      by_cases hj : i = x.scan k
      · rw [hj]
        exact h
      · exact hb i (by omega)

theorem first_event {q D : Nat} (h : B + 1 = 2*q) (hp : x.Progress D) :
    let N := x.rest 0 * D
    let j := x.scan N
    j ≤ N ∧ (∀ i, i < j → ¬ Robust (x.left i) (x.right i) (x.rest i)) ∧
      ((∀ m, j ≤ m → q ≤ x.left m ∧ x.right m < q) ∨
       (∀ m, j ≤ m → q ≤ x.right m ∧ x.left m < q)) := by
  intro N j
  obtain ⟨ha,hb,hc⟩ := x.scan_spec N
  refine ⟨ha, ?_, x.persistent_read h ?_⟩
  · intro i hi hr
    exact hb i hi ((locked_iff_robust _ _ _).mpr hr)
  · rcases hc with he | hl
    · have hd := x.drains hp 0
      rw [Nat.zero_add] at hd
      change x.rest N = 0 at hd
      unfold j
      rw [he]
      exact x.odd_lock h hd
    · exact hl

end Ledger

def hitPrefix (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then 1 else hitPrefix f n

theorem hitPrefix_le (f : Nat → Bool) (n : Nat) : hitPrefix f n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [hitPrefix]
    split
    · exact Nat.le_refl _
    · exact ih

theorem hitPrefix_witness (f : Nat → Bool) (n : Nat) :
    hitPrefix f n = 1 → ∃ j, f j = true := by
  induction n with
  | zero => intro h; exact False.elim (Nat.zero_ne_one h)
  | succ n ih =>
    rw [hitPrefix]
    split
    · next h => intro _; exact ⟨n,h⟩
    · exact ih

def pulse (f : Nat → Bool) : Ledger 1 where
  left := hitPrefix f
  right := fun _ => 0
  rest := fun n => 1 - hitPrefix f n
  balance := fun n => Nat.add_sub_of_le (hitPrefix_le f n)
  keepL := by
    intro n
    rw [hitPrefix]
    split
    · exact hitPrefix_le f n
    · exact Nat.le_refl _
  keepR := fun _ => Nat.le_refl _

def Fires {B : Nat} (x : Ledger B) : Prop :=
  ∃ n, Locked (x.left n) (x.right n) (x.rest n)

theorem pulse_iff (f : Nat → Bool) : Fires (pulse f) ↔ ∃ j, f j = true := by
  constructor
  · rintro ⟨n,h⟩
    change 0 + (1 - hitPrefix f n) < hitPrefix f n ∨ hitPrefix f n + (1 - hitPrefix f n) < 0 at h
    have hh := hitPrefix_le f n
    exact hitPrefix_witness f n (by omega)
  · rintro ⟨j,h⟩
    refine ⟨j+1, Or.inl ?_⟩
    change 0 + (1 - hitPrefix f (j+1)) < hitPrefix f (j+1)
    rw [hitPrefix, ite_eq_left h]
    exact Nat.zero_lt_one

def signal {B : Nat} (x : Ledger B) (n : Nat) : Bool :=
  decide (Locked (x.left n) (x.right n) (x.rest n))

theorem signal_iff {B : Nat} (x : Ledger B) : (∃ i, signal x i = true) ↔ Fires x := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, of_decide_eq_true h⟩
  · rintro ⟨n,h⟩
    exact ⟨n, decide_eq_true h⟩

def LPO : Prop := ∀ f : Nat → Bool, (∃ j, f j = true) ∨ ¬ (∃ j, f j = true)

def MP : Prop := ∀ f : Nat → Bool, ¬¬ (∃ j, f j = true) → ∃ j, f j = true

theorem event_decision_iff_lpo : (∀ x : Ledger 1, Fires x ∨ ¬ Fires x) ↔ LPO := by
  constructor
  · intro h f
    exact (h (pulse f)).imp (pulse_iff f).mp (mt (pulse_iff f).mpr)
  · intro h x
    exact (h (signal x)).imp (signal_iff x).mp (mt (signal_iff x).mpr)

theorem event_extraction_iff_mp : (∀ x : Ledger 1, ¬¬ Fires x → Fires x) ↔ MP := by
  constructor
  · intro h f hn
    exact (pulse_iff f).mp (h (pulse f) (mt (mt (pulse_iff f).mpr) hn))
  · intro h x hn
    exact (signal_iff x).mp (h (signal x) (mt (mt (signal_iff x).mpr) hn))

end FirstEvent
