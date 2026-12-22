import TreeAnalysis.CompletenessStrength
import TreeAnalysis.RationalOrder
import TreeAnalysis.ApartnessStrength

namespace CNNA.RealProtectedDecision

open CSR CRing TreeR
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local infix:50 " ≤ₚ " => TreeN.PathLE

private theorem le_add_nonneg (a : F) {b : F} (h : 𝟘 ≤ b) : a ≤ a+b := by
    have hh := TreeR.add_le_add_left a h
    rw [add_zero] at hh
    exact hh

private theorem add_lt_left {a b : F} (k : F) (h : a < b) : k+a < k+b := by
    rw [add_comm k a,add_comm k b]
    exact TreeR.add_lt_add_right k h

private theorem cancel_lt_right {a b k : F} (h : a+k < b+k) : a < b := by
    have hh := TreeR.add_lt_add_right (-k) h
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

private theorem cancel_lt_left {a b k : F} (h : k+a < k+b) : a < b := by
    rw [add_comm k a,add_comm k b] at h
    exact cancel_lt_right h

def LeftLock (l r k : F) : Prop := r+k < l

def Locked (l r k : F) : Prop := LeftLock l r k ∨ LeftLock r l k

def RobustL (l r k : F) : Prop :=
    ∀ i j : F, 𝟘 ≤ i → 𝟘 ≤ j → i+j=k → r+j < l+i

def Robust (l r k : F) : Prop := RobustL l r k ∨ RobustL r l k

theorem left_lock_iff_robust {l r k : F} (hk : 𝟘 ≤ k) :
        LeftLock l r k ↔ RobustL l r k := by
    constructor
    · intro h i j hi hj he
      have hj' : j ≤ k := by
        rw [← he,add_comm i j]
        exact le_add_nonneg j hi
      exact TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt (TreeR.add_le_add_left r hj') h)
        (le_add_nonneg l hi)
    · intro h
      have ht := h 𝟘 k (TreeR.le_refl _) hk (zero_add k)
      rw [add_zero] at ht
      exact ht

theorem lock_iff_robust {l r k : F} (hk : 𝟘 ≤ k) :
        Locked l r k ↔ Robust l r k :=
    ⟨fun h => h.imp (left_lock_iff_robust hk).mp (left_lock_iff_robust hk).mp,
     fun h => h.imp (left_lock_iff_robust hk).mpr (left_lock_iff_robust hk).mpr⟩

theorem mutually_exclusive {l r k : F} (hk : 𝟘 ≤ k) (hl : LeftLock l r k) :
        ¬ LeftLock r l k := by
    intro hr
    exact TreeR.lt_irrefl _ (TreeR.lt_trans (TreeR.lt_of_le_of_lt (le_add_nonneg r hk) hl)
        (TreeR.lt_of_le_of_lt (le_add_nonneg l hk) hr))

theorem left_lock_iff_majority {B l r k : F} (hb : l+r+k=B) :
        LeftLock l r k ↔ B < l+l := by
    unfold LeftLock
    rw [← hb, add_assoc]
    exact ⟨add_lt_left l,cancel_lt_left⟩

theorem persistent_left {B l r k l' r' k' : F} (hb : l+r+k=B) (hb' : l'+r'+k'=B)
        (hm : l ≤ l') (h : LeftLock l r k) : LeftLock l' r' k' :=
    (left_lock_iff_majority hb').mpr (TreeR.lt_of_lt_of_le
        ((left_lock_iff_majority hb).mp h) (TreeR.add_le_add hm hm))

theorem persistent_lock {B l r k l' r' k' : F} (hb : l+r+k=B) (hb' : l'+r'+k'=B)
        (hl : l ≤ l') (hr : r ≤ r') (h : Locked l r k) : Locked l' r' k' := by
    rcases h with h | h
    · exact Or.inl (persistent_left hb hb' hl h)
    · rw [add_comm l r] at hb
      rw [add_comm l' r'] at hb'
      exact Or.inr (persistent_left hb hb' hr h)

theorem terminal_gap_from_lock {l r k L R : F} (hl : l ≤ L) (hr : R ≤ r+k)
        (h : LeftLock l r k) : R < L :=
    TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt hr h) hl

theorem lock_from_terminal_gap {l r k L R delta : F} (hr : r ≤ R)
        (hl : L ≤ l+k) (hg : R+delta ≤ L) (h : k+k < delta) : LeftLock l r k := by
    apply cancel_lt_right (k:=k)
    rw [add_assoc]
    exact TreeR.lt_of_lt_of_le (add_lt_left r h)
        (TreeR.le_trans (TreeR.add_le_add_right delta hr) (TreeR.le_trans hg hl))

private theorem cancel_le_right {a b k : F} (h : a+k ≤ b+k) : a ≤ b := by
    have hh := TreeR.add_le_add_right (-k) h
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

theorem endpoint_bound {B l r k L R : F} (hb : l+r+k=B) (he : L+R=B)
        (hr : r ≤ R) : L ≤ l+k := by
    apply cancel_le_right (k:=r)
    have hh := TreeR.add_le_add_left L hr
    rw [he,← hb,add_right_comm l r k] at hh
    exact hh

theorem positive_gap_from_apart {L R : F} (h : R < L) :
        ∃ delta : F, 𝟘 < delta ∧ R+delta ≤ L := by
    refine ⟨L + -R,?_,?_⟩
    · exact (TreeR.pos_iff _).2 h
    · rw [← add_assoc,add_comm R L,add_assoc,add_neg_cancel,add_zero]
      exact TreeR.le_refl _

theorem small_double {delta : F} (hd : 𝟘 < delta) :
        ∃ j : TreeN, ofQ (TOField.eps (K:=QStar) j)+ofQ (TOField.eps (K:=QStar) j) < delta := by
    obtain ⟨q,hq,hq'⟩ := TreeR.exists_rat_between hd
    have hq0 : 𝟘 < q := by
        apply TreeR.lt_of_ofQ_lt
        rw [ofQ_zero]
        exact hq
    obtain ⟨i,hi⟩ := TOField.exists_eps_lt hq0
    refine ⟨s i,?_⟩
    rw [← ofQ_add,TOField.eps_succ_add]
    exact TreeR.lt_trans (TreeR.ofQ_lt_ofQ hi) hq'

structure Ledger (B : F) where
    left : TreeN → F
    right : TreeN → F
    rest : TreeN → F
    balance : ∀ n, left n+right n+rest n=B
    nonnegativeRest : ∀ n, 𝟘 ≤ rest n
    keepL : ∀ n, left n ≤ left (s n)
    keepR : ∀ n, right n ≤ right (s n)

theorem scale_lock {l r k c : F} (hc : 𝟘 < c) :
        Locked (c*l) (c*r) (c*k) ↔ Locked l r k := by
    have mul_cancel {a b : F} (h : c*a < c*b) : a < b := by
        have h' : RPos (c*(b+ -a)) := by
            rw [left_distrib,mul_neg]
            exact h
        have ha := TreeR.apart_of_apart_mul_right (Or.inr ((TreeR.pos_iff _).2 h') : RApart (c*(b+ -a)) 𝟘)
        rcases ha with hn | hp
        · have hb := TreeR.add_lt_add_right a hn
          rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hb
          exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt (TreeR.mul_lt_mul_of_pos_left hc hb)) h)
        · exact (TreeR.pos_iff _).1 hp
    unfold Locked LeftLock
    rw [← left_distrib,← left_distrib]
    exact ⟨fun h => h.imp mul_cancel mul_cancel,
        fun h => h.imp (TreeR.mul_lt_mul_of_pos_left hc) (TreeR.mul_lt_mul_of_pos_left hc)⟩

theorem sharp_gap_at_equality (r k : F) (hk : 𝟘 < k) :
        let l := r+k
        let L := l+k
        let R := r
        l+r+k=L+R ∧ R+(k+k)=L ∧ R<L ∧ ¬ Locked l r k := by
    intro l L R
    have he : l+r+k=L+R := by
        unfold L R
        rw [add_right_comm]
    have hg : R+(k+k)=L := by
        unfold R L l
        rw [add_assoc]
    have hk' : r < L := by
        have h1 := add_lt_left r hk
        rw [add_zero] at h1
        exact TreeR.lt_of_lt_of_le h1 (le_add_nonneg (r+k) (TreeR.le_of_lt hk))
    refine ⟨he,hg,hk',?_⟩
    intro h
    rcases h with hl | hr
    · exact TreeR.lt_irrefl _ hl
    · have h1 := le_add_nonneg r (TreeR.le_of_lt hk)
      have h2 := le_add_nonneg l (TreeR.le_of_lt hk)
      exact TreeR.not_lt_of_le (TreeR.le_trans h1 h2) hr

def Half : F := ofQ (TOField.eps (K:=QStar) TreeN.one)

theorem half_double : Half+Half=(𝟙 : F) := by
    unfold Half
    change ofQ (TOField.eps (K:=QStar) (s o))+ofQ (TOField.eps (K:=QStar) (s o))=𝟙
    rw [← ofQ_add,TOField.eps_succ_add,TOField.eps_zero,ofQ_one]

def Exclusive (a b l r : F) : Prop := (a ≤ l ∧ r < b) ∨ (b ≤ r ∧ l < a)

theorem balanced_obstruction (q n : F) : ¬ Exclusive q q n n := by
    intro h
    rcases h with h | h <;> exact TreeR.not_lt_of_le h.1 h.2

theorem real_split_obstruction (B q : F) (hB : 𝟘 ≤ B) :
        ∃ l r : F, 𝟘 ≤ l ∧ 𝟘 ≤ r ∧ l+r=B ∧ ¬ Exclusive q q l r := by
    let l := Half*B
    have hh : 𝟘 ≤ Half := TreeR.ofQ_le_ofQ (TOField.eps_nonneg TreeN.one)
    have hl := TreeR.mul_le_mul_of_nonneg_left hh hB
    rw [mul_zero] at hl
    refine ⟨l,l,hl,hl,?_,balanced_obstruction q l⟩
    unfold l
    rw [← right_distrib,half_double,one_mul]

namespace Ledger

variable {B : F} (x : Ledger B)

def Fires : Prop := ∃ n, Locked (x.left n) (x.right n) (x.rest n)

def StableL (n : TreeN) : Prop := ∀ m, n ≤ₚ m → LeftLock (x.left m) (x.right m) (x.rest m)

def Terminal (L R : F) : Prop := L+R=B ∧ (∀ n, x.left n ≤ L ∧ x.right n ≤ R)

theorem accounts_monotone {n m : TreeN} (h : n ≤ₚ m) :
        x.left n ≤ x.left m ∧ x.right n ≤ x.right m := by
    obtain ⟨k,hk⟩ := TreeN.exists_of_le h
    subst m
    clear h
    induction k with
    | nil =>
        change x.left n ≤ x.left (n+o) ∧ x.right n ≤ x.right (n+o)
        rw [TreeN.add_zero]
        exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
    | cons c k ih =>
        cases c
        change x.left n ≤ x.left (n+s k) ∧ x.right n ≤ x.right (n+s k)
        rw [TreeN.add_succ]
        exact ⟨TreeR.le_trans ih.1 (x.keepL _),TreeR.le_trans ih.2 (x.keepR _)⟩

theorem stable_left {n : TreeN} (h : LeftLock (x.left n) (x.right n) (x.rest n)) :
        x.StableL n := by
    intro m hm
    exact persistent_left (x.balance n) (x.balance m) (x.accounts_monotone hm).1 h

theorem rest_monotone {n m : TreeN} (h : n ≤ₚ m) : x.rest m ≤ x.rest n := by
    apply TreeR.le_of_not_lt
    intro hs
    have ha := x.accounts_monotone h
    have hh : x.left n+x.right n+x.rest n < x.left m+x.right m+x.rest m :=
        TreeR.lt_of_le_of_lt
            (TreeR.add_le_add_right (x.rest n) (TreeR.add_le_add ha.1 ha.2))
            (add_lt_left _ hs)
    rw [x.balance n,x.balance m] at hh
    exact TreeR.lt_irrefl _ hh

theorem terminal_bounds {L R : F} (h : x.Terminal L R) (n : TreeN) :
        (x.left n ≤ L ∧ L ≤ x.left n+x.rest n) ∧
        (x.right n ≤ R ∧ R ≤ x.right n+x.rest n) := by
    refine ⟨⟨(h.2 n).1,endpoint_bound (x.balance n) h.1 (h.2 n).2⟩,
        ⟨(h.2 n).2,?_⟩⟩
    have hb := x.balance n
    have he := h.1
    rw [add_comm (x.left n) (x.right n)] at hb
    rw [add_comm L R] at he
    exact endpoint_bound hb he (h.2 n).1

theorem terminal_left_gap_of_fire {L R : F} (h : x.Terminal L R)
        {n : TreeN} (hl : LeftLock (x.left n) (x.right n) (x.rest n)) : R < L :=
    terminal_gap_from_lock (x.terminal_bounds h n).1.1 (x.terminal_bounds h n).2.2 hl

theorem terminal_gap_of_fire {L R : F} (h : x.Terminal L R) (hf : x.Fires) :
        R < L ∨ L < R := by
    obtain ⟨n,hl|hr⟩ := hf
    · exact Or.inl (x.terminal_left_gap_of_fire h hl)
    · exact Or.inr (terminal_gap_from_lock (x.terminal_bounds h n).2.1
          (x.terminal_bounds h n).1.2 hr)

theorem lock_before_tail {L R delta : F} (ht : x.Terminal L R)
        (hg : R+delta ≤ L) {n : TreeN} (h : x.rest n+x.rest n < delta) :
        x.StableL n :=
    x.stable_left (lock_from_terminal_gap (x.terminal_bounds ht n).2.1
        (x.terminal_bounds ht n).1.2 hg h)

theorem finite_certificate_left {L R : F} (ht : x.Terminal L R)
        (hd : ConvergesTo x.rest 𝟘) (h : R < L) : ∃ n, x.StableL n := by
    obtain ⟨delta,hdelta,hg⟩ := positive_gap_from_apart h
    obtain ⟨j,hj⟩ := small_double hdelta
    obtain ⟨n,hn⟩ := hd j
    have hb := (hn n (TreeN.le_refl _)).1
    rw [zero_add] at hb
    exact ⟨n,x.lock_before_tail ht hg (TreeR.lt_of_le_of_lt (TreeR.add_le_add hb hb) hj)⟩

theorem fire_iff_terminal_apart {L R : F} (ht : x.Terminal L R)
        (hd : ConvergesTo x.rest 𝟘) :
        x.Fires ↔ (R < L ∨ L < R) := by
    constructor
    · exact x.terminal_gap_of_fire ht
    · intro h
      rcases h with hl | hr
      · obtain ⟨n,hn⟩ := x.finite_certificate_left ht hd hl
        exact ⟨n,Or.inl (hn n (TreeN.le_refl _))⟩
      · obtain ⟨delta,hdelta,hg⟩ := positive_gap_from_apart hr
        obtain ⟨j,hj⟩ := small_double hdelta
        obtain ⟨n,hn⟩ := hd j
        have hb := (hn n (TreeN.le_refl _)).1
        rw [zero_add] at hb
        exact ⟨n,Or.inr (lock_from_terminal_gap (x.terminal_bounds ht n).1.1
            (x.terminal_bounds ht n).2.2 hg
            (TreeR.lt_of_le_of_lt (TreeR.add_le_add hb hb) hj))⟩

theorem no_fire_of_terminal_tie {L R : F} (ht : x.Terminal L R) (he : L=R) : ¬ x.Fires := by
    intro h
    have hh := x.terminal_gap_of_fire ht h
    rw [he] at hh
    exact hh.elim (TreeR.lt_irrefl _) (TreeR.lt_irrefl _)

end Ledger

def Earliest {B : F} (x : Ledger B) : Prop :=
    ∃ n, Locked (x.left n) (x.right n) (x.rest n) ∧
        ∀ m, TreeN.PathLT m n → ¬ Locked (x.left m) (x.right m) (x.rest m)

def probe (v : F) (_hv : 𝟘 ≤ v) : Ledger ((v+𝟙)+𝟙) where
    left := fun
        | [] => v+𝟙
        | _::_ => v+𝟙+𝟙
    right := fun _ => 𝟘
    rest := fun
        | [] => 𝟙
        | _::_ => 𝟘
    balance := by
        intro n
        cases n with
        | nil =>
            change (v+𝟙)+𝟘+𝟙=v+𝟙+𝟙
            rw [add_zero]
        | cons d n =>
            change (v+𝟙+𝟙)+𝟘+𝟘=v+𝟙+𝟙
            rw [add_zero,add_zero]
    nonnegativeRest := by
        intro n
        cases n with
        | nil => exact TreeR.le_of_lt TreeR.zero_lt_one
        | cons d n => exact TreeR.le_refl _
    keepL := by
        intro n
        cases n with
        | nil => exact le_add_nonneg (v+𝟙) (TreeR.le_of_lt TreeR.zero_lt_one)
        | cons d n => exact TreeR.le_refl _
    keepR := fun _ => TreeR.le_refl _

theorem probe_zero_lock_iff (v : F) (hv : 𝟘 ≤ v) :
        Locked ((probe v hv).left o) ((probe v hv).right o) ((probe v hv).rest o) ↔ 𝟘 < v := by
    change (𝟘+𝟙<v+𝟙 ∨ v+𝟙+𝟙<𝟘) ↔ 𝟘<v
    constructor
    · intro h
      rcases h with hl | hr
      · exact cancel_lt_right hl
      · have hk := TreeR.le_trans hv (TreeR.le_trans
            (le_add_nonneg v (TreeR.le_of_lt TreeR.zero_lt_one))
            (le_add_nonneg (v+𝟙) (TreeR.le_of_lt TreeR.zero_lt_one)))
        exact False.elim (TreeR.not_lt_of_le hk hr)
    · intro h
      exact Or.inl (TreeR.add_lt_add_right 𝟙 h)

theorem probe_fires (v : F) (hv : 𝟘 ≤ v) : (probe v hv).Fires := by
    refine ⟨s o,Or.inl ?_⟩
    change 𝟘+𝟘 < (v+𝟙)+𝟙
    rw [zero_add]
    have ha := TreeR.add_le_add_right 𝟙 hv
    rw [zero_add] at ha
    exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one (TreeR.le_trans ha
        (le_add_nonneg (v+𝟙) (TreeR.le_of_lt TreeR.zero_lt_one)))

theorem probe_earliest_decides (v : F) (hv : 𝟘 ≤ v) (he : Earliest (probe v hv)) :
        𝟘 < v ∨ ¬ 𝟘 < v := by
    obtain ⟨n,hn,hm⟩ := he
    cases n with
    | nil => exact Or.inl ((probe_zero_lock_iff v hv).mp hn)
    | cons c n =>
        cases c
        exact Or.inr (fun h => hm o (TreeN.zero_lt_succ n) ((probe_zero_lock_iff v hv).mpr h))

theorem markov_real_nonneg (p : TreeN → Bool) : 𝟘 ≤ TreeR.markovReal QStar p := by
    apply (TreeR.nonneg_iff _).2
    unfold TreeR.markovReal
    exact TreeR.rnonneg_mk (TOField.seqNonneg_of_eventually_nonneg o
        (fun n _ => TreeR.markovSeq_nonneg p n))

theorem earliest_probe_implies_lpo
        (h : ∀ (v : F) (hv : 𝟘 ≤ v), Earliest (probe v hv)) : TreeR.LPO := by
    intro p
    have hv := markov_real_nonneg p
    rcases probe_earliest_decides _ hv (h _ hv) with hp | hp
    · exact Or.inl (TreeR.exists_true_of_markovReal_apart (Or.inr hp))
    · have he := TreeR.le_antisymm (TreeR.le_of_not_lt hp) hv
      exact Or.inr (TreeR.none_of_markovReal_eq_zero he)

theorem universal_earliest_implies_lpo
        (h : ∀ (B : F) (x : Ledger B), x.Fires → Earliest x) : TreeR.LPO :=
    earliest_probe_implies_lpo (fun v hv => h _ (probe v hv) (probe_fires v hv))

private theorem strict_decision_of_lpo (h : TreeR.LPO) (a b : F) :
        a < b ∨ ¬ a < b := by
    have hh := TreeR.zeroOrApart_of_lpo (K:=QStar) h (b + -a)
    rcases hh with he | ha
    · right
      intro hp
      change RPos (b + -a) at hp
      rw [he] at hp
      exact TreeR.lt_irrefl _ ((TreeR.pos_iff _).2 hp)
    · rcases ha with hn | hp
      · right
        intro h'
        exact TreeR.not_lt_of_le (TreeR.le_of_lt hn) ((TreeR.pos_iff _).2 h')
      · exact Or.inl ((TreeR.pos_iff _).1 hp)

private theorem bounded_scan (P : TreeN → Prop) (h : ∀ n, P n ∨ ¬ P n) (K : TreeN) :
        (∃ i, i ≤ₚ K ∧ P i ∧ ∀ j, TreeN.PathLT j i → ¬ P j) ∨
        (∀ j, j ≤ₚ K → ¬ P j) := by
    induction K with
    | nil =>
        rcases h o with hp | hp
        · exact Or.inl ⟨o,TreeN.le_refl _,hp,
              fun j hj => False.elim (TreeN.not_lt_zero _ hj)⟩
        · right
          intro j hj
          have he := TreeN.le_antisymm hj (TreeN.zero_le _)
          rw [he]
          exact hp
    | cons c k ih =>
        cases c
        rcases ih with ⟨i,hi,hp,hm⟩ | hn
        · exact Or.inl ⟨i,TreeN.le_trans hi (TreeN.le_succ _),hp,hm⟩
        · rcases h (s k) with hp | hp
          · exact Or.inl ⟨s k,TreeN.le_refl _,hp,fun j hj => hn j (TreeN.le_of_lt_succ hj)⟩
          · right
            intro j hj
            rcases TreeN.eq_or_lt_of_le hj with he | hl
            · rw [he]
              exact hp
            · exact hn j (TreeN.le_of_lt_succ hl)

theorem universal_earliest_iff_lpo :
        (∀ (B : F) (x : Ledger B), x.Fires → Earliest x) ↔ TreeR.LPO := by
    constructor
    · exact universal_earliest_implies_lpo
    · intro h B x hx
      obtain ⟨K,hK⟩ := hx
      let P := fun n => Locked (x.left n) (x.right n) (x.rest n)
      have hd : ∀ n, P n ∨ ¬ P n := by
          intro n
          rcases strict_decision_of_lpo h (x.right n+x.rest n) (x.left n) with hl | hl
          · exact Or.inl (Or.inl hl)
          · rcases strict_decision_of_lpo h (x.left n+x.rest n) (x.right n) with hr | hr
            · exact Or.inl (Or.inr hr)
            · exact Or.inr (fun e => e.elim hl hr)
      rcases bounded_scan P hd K with ⟨i,hi,hp,hm⟩ | hn
      · exact ⟨i,hp,hm⟩
      · exact False.elim (hn K (TreeN.le_refl _) hK)

theorem probe_earliest_iff_lpo :
        (∀ (v : F) (hv : 𝟘 ≤ v), Earliest (probe v hv)) ↔ TreeR.LPO :=
    ⟨earliest_probe_implies_lpo,
     fun h v hv => universal_earliest_iff_lpo.mpr h _ (probe v hv) (probe_fires v hv)⟩

theorem probe_accounts_nonnegative (v : F) (hv : 𝟘 ≤ v) (n : TreeN) :
        𝟘 ≤ (probe v hv).left n ∧ 𝟘 ≤ (probe v hv).right n := by
    have h1 := le_add_nonneg v (TreeR.le_of_lt TreeR.zero_lt_one)
    have h2 := le_add_nonneg (v+𝟙) (TreeR.le_of_lt TreeR.zero_lt_one)
    cases n with
    | nil => exact ⟨TreeR.le_trans hv h1,TreeR.le_refl _⟩
    | cons d n => exact ⟨TreeR.le_trans hv (TreeR.le_trans h1 h2),TreeR.le_refl _⟩

theorem probe_drains (v : F) (hv : 𝟘 ≤ v) (n : TreeN) :
        (probe v hv).rest (s n)=𝟘 := rfl

theorem probe_terminal (v : F) (hv : 𝟘 ≤ v) :
        (probe v hv).Terminal (v+𝟙+𝟙) 𝟘 := by
    refine ⟨add_zero _,?_⟩
    intro n
    constructor
    · cases n with
      | nil => exact le_add_nonneg (v+𝟙) (TreeR.le_of_lt TreeR.zero_lt_one)
      | cons d n => exact TreeR.le_refl _
    · exact TreeR.le_refl _

end CNNA.RealProtectedDecision
