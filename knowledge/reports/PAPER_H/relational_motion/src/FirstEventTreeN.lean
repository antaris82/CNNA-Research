import TreeNumbers.PathOrder

namespace CNNA.FirstEventTreeN

open TreeN
local infix:50 " <ₚ " => TreeN.PathLT
local infix:50 " ≤ₚ " => TreeN.PathLE
local notation "o" => TreeN.zero
local notation "u" => TreeN.one
local notation "s" => TreeN.succ
local notation "dbl" => fun n : TreeN => n+n

private theorem add_le {a b c d : TreeN} (h : a ≤ₚ b) (k : c ≤ₚ d) : a+c ≤ₚ b+d :=
    le_trans (add_le_add_right c h) (add_le_add_left b k)

private theorem add_lt_left {a b c d : TreeN} (h : a <ₚ b) (k : c ≤ₚ d) : a+c <ₚ b+d :=
    lt_of_lt_of_le (add_lt_add_right c h) (add_le_add_left b k)

private theorem add_lt_right {a b c d : TreeN} (h : a ≤ₚ b) (k : c <ₚ d) : a+c <ₚ b+d :=
    lt_of_le_of_lt (add_le_add_right c h) (add_lt_add_left b k)

private theorem le_zero_eq {a : TreeN} (h : a ≤ₚ o) : a = o :=
    le_antisymm h (zero_le _)

private theorem lt_of_le_ne {a b : TreeN} (h : a ≤ₚ b) (e : a ≠ b) : a <ₚ b :=
    (eq_or_lt_of_le h).resolve_left e

private theorem dbl_le_iff {a b : TreeN} : dbl a ≤ₚ dbl b ↔ a ≤ₚ b := by
    constructor
    · intro h
      apply le_of_not_lt
      intro k
      exact not_lt_of_le h (add_lt_left k (le_of_lt k))
    · intro h
      exact add_le h h

private theorem dbl_succ (n : TreeN) : dbl (s n) = s (s (dbl n)) := by
    change s n + s n = _
    rw [succ_add, add_succ]

private theorem odd_ne_even (a b : TreeN) : s (dbl a) ≠ dbl b := by
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => exact fun h => nomatch h
      | cons c b =>
        cases c
        change s (dbl o) ≠ dbl (s b)
        rw [dbl_succ]
        intro h
        have e := succ_injective h
        exact nomatch e
    | cons c a ih =>
      cases c
      change s (dbl (s a)) ≠ dbl b
      rw [dbl_succ]
      cases b with
      | nil => exact fun h => nomatch h
      | cons d b =>
        cases d
        change s (s (s (dbl a))) ≠ dbl (s b)
        rw [dbl_succ]
        intro h
        exact ih b (succ_injective (succ_injective h))

def Exclusive (a b l r : TreeN) : Prop :=
    (a ≤ₚ l ∧ r <ₚ b) ∨ (b ≤ₚ r ∧ l <ₚ a)

def Locked (l r k : TreeN) : Prop := r+k <ₚ l ∨ l+k <ₚ r

instance (l r k : TreeN) : Decidable (Locked l r k) := by
    unfold Locked
    infer_instance

def Robust (l r k : TreeN) : Prop :=
    (∀ i j : TreeN, i+j=k → r+j <ₚ l+i) ∨
    (∀ i j : TreeN, i+j=k → l+i <ₚ r+j)

theorem locked_iff_robust (l r k : TreeN) : Locked l r k ↔ Robust l r k := by
    constructor
    · intro h
      rcases h with hl | hr
      · left
        intro i j e
        have hj : j ≤ₚ k := by rw [← e,add_comm i j]; exact le_add j i
        exact lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left r hj) hl) (le_add l i)
      · right
        intro i j e
        have hi : i ≤ₚ k := by rw [← e]; exact le_add i j
        exact lt_of_lt_of_le (lt_of_le_of_lt (add_le_add_left l hi) hr) (le_add r j)
    · intro h
      rcases h with hl | hr
      · left
        have e := hl o k (zero_add k)
        rw [add_zero] at e
        exact e
      · right
        have e := hr k o (add_zero k)
        rw [add_zero] at e
        exact e

private theorem left_majority {B l r k : TreeN} (h : l+r+k=B) : r+k <ₚ l ↔ B <ₚ dbl l := by
    rw [← h, add_assoc]
    exact ⟨add_lt_add_left l,lt_of_add_lt_add_left⟩

private theorem right_majority {B l r k : TreeN} (h : l+r+k=B) : l+k <ₚ r ↔ B <ₚ dbl r := by
    apply left_majority
    rw [add_comm r l]
    exact h

theorem locked_iff_majority {B l r k : TreeN} (h : l+r+k=B) :
        Locked l r k ↔ B <ₚ dbl l ∨ B <ₚ dbl r := by
    unfold Locked
    rw [left_majority h,right_majority h]

private theorem left_read {q l r k : TreeN} (h : s (l+r+k)=dbl q) (hl : r+k <ₚ l) :
        q ≤ₚ l ∧ r <ₚ q := by
    have hm := (left_majority rfl).mp hl
    have hs := succ_le_of_lt hm
    rw [h] at hs
    have hq := dbl_le_iff.mp hs
    refine ⟨hq, ?_⟩
    rcases le_or_lt q r with hr | hr
    · have hsum : dbl q ≤ₚ l+r+k := le_trans (add_le hq hr) (le_add _ _)
      rw [← h] at hsum
      exact False.elim (not_lt_of_le hsum (lt_succ_self _))
    · exact hr

private theorem right_read {q l r k : TreeN} (h : s (l+r+k)=dbl q) (hr : l+k <ₚ r) :
        q ≤ₚ r ∧ l <ₚ q := by
    apply left_read (k:=k) (r:=l)
    · rw [add_comm r l]
      exact h
    · exact hr

theorem locked_iff_read {q l r k : TreeN} (h : s (l+r+k)=dbl q) :
        Locked l r k ↔ Exclusive q q l r := by
    constructor
    · intro e
      exact e.imp (left_read h) (right_read h)
    · intro e
      apply (locked_iff_majority rfl).mpr
      rcases e with hl | hr
      · left
        exact lt_of_succ_le (by rw [h]; exact dbl_le_iff.mpr hl.1)
      · right
        exact lt_of_succ_le (by rw [h]; exact dbl_le_iff.mpr hr.1)

theorem universal_read_iff {a b B : TreeN} (ha : o <ₚ a) (hb : o <ₚ b) :
        (∀ l r : TreeN, l+r=B → Exclusive a b l r) ↔ s B=a+b := by
    constructor
    · intro h
      have hu : B <ₚ a+b := by
        rcases le_or_lt (a+b) B with hg | hg
        · obtain ⟨k, hk⟩ := exists_of_le hg
          have he := h a (b+k) (by rw [hk,add_assoc])
          rcases he with e | e
          · exact False.elim (not_lt_of_le (le_add b k) e.2)
          · exact False.elim (lt_irrefl a e.2)
        · exact hg
      have hB : a ≤ₚ B := by
        rcases h B o (add_zero B) with e | e
        · exact e.1
        · exact False.elim (not_lt_of_le e.1 hb)
      obtain ⟨a', ea⟩ := pos_iff_succ ha
      have ha' : a' ≤ₚ B := le_trans (by rw [ea]; exact le_of_lt (lt_succ_self _)) hB
      obtain ⟨k,hk⟩ := exists_of_le ha'
      have e := h a' k hk.symm
      have hbk : b ≤ₚ k := by
        rcases e with e | e
        · rw [ea] at e
          exact False.elim (not_lt_of_le e.1 (lt_succ_self _))
        · exact e.1
      apply le_antisymm (succ_le_of_lt hu)
      rw [ea,succ_add,hk]
      exact PathLE.succ_le _ _ (add_le_add_left a' hbk)
    · intro h l r ht
      rcases le_or_lt a l with hl | hl
      · left
        refine ⟨hl,?_⟩
        rcases le_or_lt b r with hr | hr
        · have e := add_le hl hr
          rw [← h,ht] at e
          exact False.elim (not_lt_of_le e (lt_succ_self _))
        · exact hr
      · right
        refine ⟨?_,hl⟩
        apply le_of_not_lt
        intro hr
        have he : s l+s r ≤ₚ a+b := add_le (succ_le_of_lt hl) (succ_le_of_lt hr)
        rw [succ_add,add_succ,ht,← h] at he
        exact not_lt_of_le he (lt_succ_self _)

theorem balanced_obstruction (q n : TreeN) : ¬ Exclusive q q n n := by
    intro h
    rcases h with h | h <;> exact not_lt_of_le h.1 h.2

theorem split_twice_obstruction (B q : TreeN) :
        ∃ l r, l+r=dbl B ∧ ¬ Exclusive q q l r :=
    ⟨B,B,rfl,balanced_obstruction q B⟩

theorem scale_lock {l r k a : TreeN} (ha : o <ₚ a) :
        Locked (a*l) (a*r) (a*k) ↔ Locked l r k := by
    unfold Locked
    rw [← left_distrib,← left_distrib]
    constructor
    · intro h
      exact h.imp lt_of_mul_lt_mul_left lt_of_mul_lt_mul_left
    · intro h
      exact h.imp (mul_lt_mul_left ha) (mul_lt_mul_left ha)

structure Ledger (B : TreeN) where
    left : TreeN → TreeN
    right : TreeN → TreeN
    rest : TreeN → TreeN
    balance : ∀ n, left n+right n+rest n=B
    keepL : ∀ n, left n ≤ₚ left (s n)
    keepR : ∀ n, right n ≤ₚ right (s n)

namespace Ledger

variable {B : TreeN} (x : Ledger B)

def Stable (n : TreeN) : Prop :=
    (∀ m, n ≤ₚ m → x.right m+x.rest m <ₚ x.left m) ∨
    (∀ m, n ≤ₚ m → x.left m+x.rest m <ₚ x.right m)

def Progress (D : TreeN) : Prop :=
    ∀ n, o <ₚ x.rest n → x.rest (n+D) <ₚ x.rest n

private theorem accounts_monotone {n m : TreeN} (h : n ≤ₚ m) :
        x.left n ≤ₚ x.left m ∧ x.right n ≤ₚ x.right m := by
    obtain ⟨k,hk⟩ := exists_of_le h
    subst m
    clear h
    induction k with
    | nil =>
      change x.left n ≤ₚ x.left (n+o) ∧ x.right n ≤ₚ x.right (n+o)
      rw [add_zero]
      exact ⟨le_refl _,le_refl _⟩
    | cons c k ih =>
      cases c
      change x.left n ≤ₚ x.left (n+s k) ∧ x.right n ≤ₚ x.right (n+s k)
      rw [add_succ]
      exact ⟨le_trans ih.1 (x.keepL _),le_trans ih.2 (x.keepR _)⟩

theorem monotone {n m : TreeN} (h : n ≤ₚ m) :
        x.left n ≤ₚ x.left m ∧ x.right n ≤ₚ x.right m ∧ x.rest m ≤ₚ x.rest n := by
    have ha := x.accounts_monotone h
    refine ⟨ha.1,ha.2,?_⟩
    apply le_of_not_lt
    intro hr
    have e := add_lt_right (add_le ha.1 ha.2) hr
    rw [x.balance n,x.balance m] at e
    exact lt_irrefl _ e

theorem stable_iff (n : TreeN) : x.Stable n ↔ Locked (x.left n) (x.right n) (x.rest n) := by
    constructor
    · intro h
      exact h.imp (fun hl => hl n (le_refl _)) (fun hr => hr n (le_refl _))
    · intro h
      rcases h with hl | hr
      · left
        intro m hm
        apply (left_majority (x.balance m)).mpr
        exact lt_of_lt_of_le ((left_majority (x.balance n)).mp hl)
            (dbl_le_iff.mpr (x.monotone hm).1)
      · right
        intro m hm
        apply (right_majority (x.balance m)).mpr
        exact lt_of_lt_of_le ((right_majority (x.balance n)).mp hr)
            (dbl_le_iff.mpr (x.monotone hm).2.1)

theorem persistent_read {q n : TreeN} (h : s B=dbl q)
        (hl : Locked (x.left n) (x.right n) (x.rest n)) :
        (∀ m, n ≤ₚ m → q ≤ₚ x.left m ∧ x.right m <ₚ q) ∨
        (∀ m, n ≤ₚ m → q ≤ₚ x.right m ∧ x.left m <ₚ q) := by
    rcases (x.stable_iff n).mpr hl with hl | hr
    · left
      intro m hm
      exact left_read (by rw [x.balance m]; exact h) (hl m hm)
    · right
      intro m hm
      exact right_read (by rw [x.balance m]; exact h) (hr m hm)

theorem reserve_bound {D : TreeN} (hp : x.Progress D) (n k : TreeN) :
        x.rest (n+k*D)+k ≤ₚ x.rest n ∨ x.rest (n+k*D)=o := by
    induction k with
    | nil =>
      change x.rest (n+o*D)+o ≤ₚ x.rest n ∨ _
      rw [zero_mul,add_zero,add_zero]
      exact Or.inl (le_refl _)
    | cons c k ih =>
      cases c
      change x.rest (n+s k*D)+s k ≤ₚ x.rest n ∨ x.rest (n+s k*D)=o
      rw [succ_mul,add_comm D (k*D),← add_assoc]
      by_cases he : x.rest (n+k*D)=o
      · exact Or.inr (le_zero_eq (he ▸ (x.monotone (le_add (n+k*D) D)).2.2))
      · have hk := ih.resolve_right he
        have hs := succ_le_of_lt (hp (n+k*D) (pos_of_ne_zero he))
        left
        rw [add_succ,← succ_add]
        exact le_trans (add_le_add_right k hs) hk

theorem drains {D : TreeN} (hp : x.Progress D) (n : TreeN) :
        x.rest (n+x.rest n*D)=o := by
    rcases x.reserve_bound hp n (x.rest n) with h | h
    · have h' : x.rest n+x.rest (n+x.rest n*D) ≤ₚ x.rest n+o := by
        rw [add_zero,add_comm]
        exact h
      exact le_zero_eq (le_of_add_le_add_left h')
    · exact h

theorem drained_lock_iff {n : TreeN} (h : x.rest n=o) :
        Locked (x.left n) (x.right n) (x.rest n) ↔ x.left n≠x.right n := by
    unfold Locked
    rw [h,add_zero,add_zero]
    constructor
    · intro h
      rcases h with h | h
      · exact (ne_of_lt h).symm
      · exact ne_of_lt h
    · intro h
      rcases lt_or_eq_or_gt (x.left n) (x.right n) with e | e | e
      · exact Or.inr e
      · exact False.elim (h e)
      · exact Or.inl e

theorem odd_lock {q n : TreeN} (h : s B=dbl q) (he : x.rest n=o) :
        Locked (x.left n) (x.right n) (x.rest n) := by
    apply (x.drained_lock_iff he).mpr
    intro e
    have hb := x.balance n
    rw [he,add_zero,← e] at hb
    apply odd_ne_even (x.left n) q
    change s (x.left n+x.left n)=q+q
    rw [hb]
    exact h

theorem symmetric_stall {q D : TreeN} (h : s B=dbl q)
        (hs : ∀ n, x.left n=x.right n) : ¬ x.Progress D := by
    intro hp
    have he := x.drains hp o
    exact ((x.drained_lock_iff he).mp (x.odd_lock h he)) (hs _)

def scan : TreeN → TreeN
    | [] => o
    | _::k => let i := scan k
              if Locked (x.left i) (x.right i) (x.rest i) then i else s k

theorem scan_spec (K : TreeN) :
        x.scan K ≤ₚ K ∧
        (∀ i, i <ₚ x.scan K → ¬ Locked (x.left i) (x.right i) (x.rest i)) ∧
        (x.scan K=K ∨ Locked (x.left (x.scan K)) (x.right (x.scan K)) (x.rest (x.scan K))) := by
    induction K with
    | nil =>
      exact ⟨le_refl _,fun i hi => False.elim (not_lt_zero i hi),Or.inl rfl⟩
    | cons c k ih =>
      cases c
      obtain ⟨ha,hb,hc⟩ := ih
      have es : x.scan (UnitChild.only::k) = (if Locked (x.left (x.scan k)) (x.right (x.scan k)) (x.rest (x.scan k)) then x.scan k else s k) := rfl
      by_cases h : Locked (x.left (x.scan k)) (x.right (x.scan k)) (x.rest (x.scan k))
      · simp only [es,ite_eq_left h]
        exact ⟨le_trans ha (le_of_lt (lt_succ_self _)),hb,Or.inr h⟩
      · simp only [es,ite_eq_right h]
        have he := hc.resolve_right h
        refine ⟨le_refl _,?_,Or.inl rfl⟩
        intro i hi
        by_cases hj : i=x.scan k
        · rw [hj]
          exact h
        · apply hb
          rw [he]
          exact lt_of_le_ne (le_of_lt_succ hi) (fun e => hj (e.trans he.symm))

theorem first_event {q D : TreeN} (h : s B=dbl q) (hp : x.Progress D) :
        let K := x.rest o*D
        let j := x.scan K
        j ≤ₚ K ∧ (∀ i, i <ₚ j → ¬ Robust (x.left i) (x.right i) (x.rest i)) ∧
        ((∀ m, j ≤ₚ m → q ≤ₚ x.left m ∧ x.right m <ₚ q) ∨
         (∀ m, j ≤ₚ m → q ≤ₚ x.right m ∧ x.left m <ₚ q)) := by
    intro K j
    obtain ⟨ha,hb,hc⟩ := x.scan_spec K
    refine ⟨ha,?_,x.persistent_read h ?_⟩
    · intro i hi hr
      exact hb i hi ((locked_iff_robust _ _ _).mpr hr)
    · rcases hc with he | hl
      · have hd := x.drains hp o
        rw [zero_add] at hd
        change x.rest K=o at hd
        unfold j
        rw [he]
        exact x.odd_lock h hd
      · exact hl

end Ledger

def hitPrefix (f : TreeN → Bool) : TreeN → TreeN
    | [] => o
    | _::n => if f n then u else hitPrefix f n

theorem hitPrefix_le (f : TreeN → Bool) (n : TreeN) : hitPrefix f n ≤ₚ u := by
    induction n with
    | nil => exact zero_le _
    | cons c n ih =>
      rw [hitPrefix]
      split
      · exact le_refl _
      · exact ih

theorem hitPrefix_witness (f : TreeN → Bool) (n : TreeN) :
        hitPrefix f n=u → ∃ j, f j=true := by
    induction n with
    | nil => intro h; exact nomatch h
    | cons c n ih =>
      rw [hitPrefix]
      split
      · next h => exact fun _ => ⟨n,h⟩
      · exact ih

def pulse (f : TreeN → Bool) : Ledger u where
    left := hitPrefix f
    right := fun _ => o
    rest := fun n => diff (hitPrefix f n) u
    balance := fun n => by rw [add_zero]; exact add_diff (hitPrefix_le f n)
    keepL := by
      intro n
      change hitPrefix f n ≤ₚ hitPrefix f (s n)
      rw [show hitPrefix f (s n) = (if f n then u else hitPrefix f n) from rfl]
      split
      · exact hitPrefix_le f n
      · exact le_refl _
    keepR := fun _ => le_refl _

def Fires {B : TreeN} (x : Ledger B) : Prop := ∃ n, Locked (x.left n) (x.right n) (x.rest n)

theorem pulse_iff (f : TreeN → Bool) : Fires (pulse f) ↔ ∃ j, f j=true := by
    constructor
    · rintro ⟨n,h⟩
      change o+diff (hitPrefix f n) u <ₚ hitPrefix f n ∨
        hitPrefix f n+diff (hitPrefix f n) u <ₚ o at h
      have hp := hitPrefix_le f n
      rcases eq_or_lt_of_le hp with e | e
      · exact hitPrefix_witness f n e
      · have ez := le_zero_eq (le_of_lt_succ e)
        rw [ez] at h
        exact False.elim (h.elim (not_lt_zero _) (not_lt_zero _))
    · rintro ⟨j,h⟩
      refine ⟨s j,Or.inl ?_⟩
      change o+diff (hitPrefix f (s j)) u <ₚ hitPrefix f (s j)
      rw [show hitPrefix f (s j) = (if f j then u else hitPrefix f j) from rfl,ite_eq_left h]
      exact zero_lt_succ _

def signal {B : TreeN} (x : Ledger B) (n : TreeN) : Bool := decide (Locked (x.left n) (x.right n) (x.rest n))

theorem signal_iff {B : TreeN} (x : Ledger B) : (∃ i, signal x i=true) ↔ Fires x := by
    constructor
    · rintro ⟨n,h⟩
      exact ⟨n,of_decide_eq_true h⟩
    · rintro ⟨n,h⟩
      exact ⟨n,decide_eq_true h⟩

def LPO : Prop := ∀ f : TreeN → Bool, (∃ j, f j=true) ∨ ¬ (∃ j, f j=true)
def MP : Prop := ∀ f : TreeN → Bool, ¬¬ (∃ j, f j=true) → ∃ j, f j=true

theorem event_decision_iff_lpo : (∀ x : Ledger u, Fires x ∨ ¬ Fires x) ↔ LPO := by
    constructor
    · intro h f
      exact (h (pulse f)).imp (pulse_iff f).mp (mt (pulse_iff f).mpr)
    · intro h x
      exact (h (signal x)).imp (signal_iff x).mp (mt (signal_iff x).mpr)

theorem event_extraction_iff_mp : (∀ x : Ledger u, ¬¬ Fires x → Fires x) ↔ MP := by
    constructor
    · intro h f hn
      exact (pulse_iff f).mp (h (pulse f) (mt (mt (pulse_iff f).mpr) hn))
    · intro h x hn
      exact (signal_iff x).mp (h (signal x) (mt (mt (signal_iff x).mpr) hn))

end CNNA.FirstEventTreeN
