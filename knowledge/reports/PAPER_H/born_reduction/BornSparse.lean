import TreeAnalysis.RationalOrder
import TreeAnalysis.CompletenessScope

open CSR CRing TField TOField TreeR
namespace CNNA.BornSparse

local notation "F" => TreeR QStar
local notation "A" => TreeN → TreeR QStar
local notation "N" => (TreeR.natR : TreeN → F)
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≤ₚ " => TreeN.PathLE

def hits (m : TreeN → Bool) : TreeN → TreeN
    | [] => o
    | _::n => if m n then s (hits m n) else hits m n

def Sparse (q : A) (k : TreeN) : Prop :=
    q o = 𝟘 ∧ (∃ h : TreeN, ∀ j, h ≤ₚ j → q j = 𝟙) ∧
    ∃ m : TreeN → Bool, (∀ n, m n = false → q (s n) = q n) ∧ (∀ n, hits m n ≤ₚ k)

def Within (p q : A) (d : F) : Prop :=
    ∀ n, p n ≤ q n + d ∧ q n ≤ p n + d

def Tail (p : A) (b : TreeN) (r : F) : Prop :=
    ∀ n, b ≤ₚ n → p (s n) ≤ p n + r

theorem step_hits (m : TreeN → Bool) (n : TreeN) :
        hits m (s n) = if m n then s (hits m n) else hits m n := rfl

theorem cast_succ (n : TreeN) : N (s n) = 𝟙 + N n :=
    ofQ_add 𝟙 (natCast n)

theorem cast_le {i j : TreeN} (h : i ≤ₚ j) : N i ≤ N j :=
    ofQ_le_ofQ (TOField.natCast_le h)

theorem add_nn {x y : F} (h : 𝟘 ≤ x) (g : 𝟘 ≤ y) : 𝟘 ≤ x+y := by
    have e := TreeR.add_le_add h g
    rw [zero_add] at e
    exact e

theorem drop_right {x y z : F} (h : x + z ≤ y + z) : x ≤ y := by
    have e := TreeR.add_le_add_right (-z) h
    rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at e
    exact e

theorem mul_right {x y z : F} (h : 𝟘 ≤ z) (g : x ≤ y) : x*z ≤ y*z := by
    rw [mul_comm x,mul_comm y]
    exact TreeR.mul_le_mul_of_nonneg_left h g

theorem jump {p q : A} {d r : F} {b : TreeN} (h : Within p q d)
        (hp : Tail p b r) (n : TreeN) (hn : b ≤ₚ n) :
        q (s n) ≤ q n + (r+(d+d)) := by
    have e := TreeR.le_trans (h (s n)).2 (TreeR.add_le_add_right d
        (TreeR.le_trans (hp n hn) (TreeR.add_le_add_right r (h n).1)))
    rw [add_assoc (q n) d r,add_comm d r,add_assoc (q n),add_assoc r] at e
    exact e

theorem no_hit {q : A} {m : TreeN → Bool} (hz : q o = 𝟘)
        (hm : ∀ n, m n = false → q (s n) = q n) (n : TreeN) (h : hits m n = o) :
        q n = 𝟘 := by
    induction n with
    | nil => exact hz
    | cons u n ih =>
        cases u
        change hits m (s n) = o at h
        rw [step_hits] at h
        cases e : m n with
        | false =>
            rw [e] at h
            exact (hm n e).trans (ih h)
        | true =>
            rw [e] at h
            exact False.elim (TreeN.ne_of_lt (TreeN.zero_lt_succ (hits m n)) h.symm)

theorem tail_ledger {p q : A} {d r : F} {b : TreeN} {m : TreeN → Bool}
        (h : Within p q d) (hp : Tail p b r)
        (hm : ∀ n, m n = false → q (s n) = q n)
        (n : TreeN) (hn : b ≤ₚ n) :
        q n + N (hits m b)*(r+(d+d)) ≤ q b + N (hits m n)*(r+(d+d)) := by
    induction n with
    | nil =>
        have e := TreeN.le_antisymm hn (TreeN.zero_le _)
        rw [e]
        exact TreeR.le_refl _
    | cons u n ih =>
        cases u
        change b ≤ₚ s n at hn
        rcases TreeN.eq_or_lt_of_le hn with he|hl
        · rw [he]
          exact TreeR.le_refl _
        have hb := TreeN.le_of_lt_succ hl
        let t := r+(d+d)
        change q (s n) + N (hits m b)*t ≤ q b + N (hits m (s n))*t
        rw [step_hits]
        cases e : m n with
        | false =>
            rw [hm n e]
            exact ih hb
        | true =>
            change q (s n) + N (hits m b)*t ≤ q b + N (s (hits m n))*t
            rw [cast_succ,right_distrib,one_mul,add_comm t,← add_assoc]
            have g := TreeR.add_le_add_right (N (hits m b)*t) (jump h hp n hb)
            rw [add_right_comm] at g
            exact TreeR.le_trans g (TreeR.add_le_add_right t (ih hb))

theorem tail_cover {p q : A} {d r : F} {b k : TreeN} {m : TreeN → Bool}
        (h : Within p q d) (hp : Tail p b r) (hd : 𝟘 ≤ d) (hr : 𝟘 ≤ r)
        (hm : ∀ n, m n = false → q (s n) = q n) (hcount : ∀ n, hits m n ≤ₚ k)
        (ht : ∃ j : TreeN, ∀ n, j ≤ₚ n → q n = 𝟙) :
        𝟙 + N (hits m b)*(r+(d+d)) ≤ q b + N k*(r+(d+d)) := by
    obtain ⟨j,hj⟩ := ht
    let n := TreeN.maxN j b
    have g := tail_ledger h hp hm n (TreeN.le_maxN_right _ _)
    rw [hj n (TreeN.le_maxN_left _ _)] at g
    exact TreeR.le_trans g (TreeR.add_le_add_left _ (mul_right
        (add_nn hr (add_nn hd hd)) (cast_le (hcount n))))

theorem lower {p q : A} {d r : F} {b k : TreeN} (h : Within p q d)
        (hp : Tail p b r) (hs : Sparse q (s k)) (hd : 𝟘 ≤ d) (hr : 𝟘 ≤ r) :
        𝟙 ≤ N (s k)*(r+(d+d)) ∨ 𝟙 ≤ p b+d + N k*(r+(d+d)) := by
    obtain ⟨hz,ht,m,hm,hc⟩ := hs
    have hh := tail_cover h hp hd hr hm hc ht
    rcases TreeN.eq_or_lt_of_le (TreeN.zero_le (hits m b)) with he|hl
    · left
      rw [no_hit hz hm b he.symm,← he] at hh
      change 𝟙 + 𝟘*(r+(d+d)) ≤ 𝟘 + N (s k)*(r+(d+d)) at hh
      rw [zero_mul,add_zero,zero_add] at hh
      exact hh
    right
    let t := r+(d+d)
    have h1 := cast_le (TreeN.succ_le_of_lt hl)
    change (𝟙 : F) ≤ N (hits m b) at h1
    have h2 := mul_right (add_nn hr (add_nn hd hd)) h1
    rw [one_mul] at h2
    have h3 := TreeR.le_trans (TreeR.add_le_add_left 𝟙 h2) hh
    rw [cast_succ,right_distrib,one_mul,add_comm (r+(d+d)),← add_assoc (q b)] at h3
    exact TreeR.le_trans (drop_right h3) (TreeR.add_le_add_right _ (h b).2)

theorem all_late {p q : A} {d r : F} {k : TreeN} (h : Within p q d)
        (hp : Tail p o r) (hs : Sparse q k) (hd : 𝟘 ≤ d) (hr : 𝟘 ≤ r) :
        𝟙 ≤ N k*(r+(d+d)) := by
    obtain ⟨hz,ht,m,hm,hc⟩ := hs
    have hh := tail_cover h hp hd hr hm hc ht
    rw [hz,zero_add] at hh
    change 𝟙 + 𝟘*(r+(d+d)) ≤ N k*(r+(d+d)) at hh
    rw [zero_mul,add_zero] at hh
    exact hh

end CNNA.BornSparse
