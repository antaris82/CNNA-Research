import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CumulativeCut

local notation "R" => TreeR QStar

abbrev Point := {x : R // 𝟘 ≤ x ∧ x ≤ 𝟙}

def low : Point := ⟨𝟘, TreeR.le_refl _, TreeR.le_of_lt TreeR.zero_lt_one⟩
def high : Point := ⟨𝟙, TreeR.le_of_lt TreeR.zero_lt_one, TreeR.le_refl _⟩

structure Mesh where
    n : Nat
    atIndex : Nat → Point
    start : atIndex 0 = low
    finish : atIndex n = high
    mono : ∀ i j, i ≤ j → (atIndex i).val ≤ (atIndex j).val

def three (a b : Point) (h : a.val ≤ b.val) : Mesh where
    n := 3
    atIndex := fun i => match i with
        | 0 => low
        | 1 => a
        | 2 => b
        | _ + 3 => high
    start := rfl
    finish := rfl
    mono := by
        intro i j hij
        match i, j with
        | 0, 0 => exact TreeR.le_refl _
        | 0, 1 => exact a.property.1
        | 0, 2 => exact b.property.1
        | 0, _ + 3 => exact high.property.1
        | 1, 0 => exact False.elim (by omega)
        | 1, 1 => exact TreeR.le_refl _
        | 1, 2 => exact h
        | 1, _ + 3 => exact a.property.2
        | 2, 0 | 2, 1 => exact False.elim (by omega)
        | 2, 2 => exact TreeR.le_refl _
        | 2, _ + 3 => exact b.property.2
        | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => exact False.elim (by omega)
        | _ + 3, _ + 3 => exact TreeR.le_refl _

abbrev Selector := Mesh → Nat

def Valid (w : Selector) : Prop :=
    ∀ m, w m < m.n ∧ (m.atIndex (w m)).val ≠ (m.atIndex (w m + 1)).val

def Coherent (w : Selector) : Prop :=
    ∀ (m l : Mesh) (i j : Nat), i ≤ m.n → j ≤ l.n → m.atIndex i = l.atIndex j →
    (w m < i ↔ w l < j)

def Normal (s : Point → Bool) : Prop :=
    s low = false ∧ s high = true ∧ ∀ a b : Point, a.val ≤ b.val → s a = true → s b = true

def Represents (s : Point → Bool) (w : Selector) : Prop :=
    ∀ (m : Mesh) (i : Nat), i ≤ m.n → (w m < i ↔ s (m.atIndex i) = true)

def split (a : Point) : Mesh where
    n := 2
    atIndex := fun i => match i with
        | 0 => low
        | 1 => a
        | _ + 2 => high
    start := rfl
    finish := rfl
    mono := by
        intro i j hij
        match i, j with
        | 0, 0 => exact TreeR.le_refl _
        | 0, 1 => exact a.property.1
        | 0, _ + 2 => exact high.property.1
        | 1, 0 => exact False.elim (by omega)
        | 1, 1 => exact TreeR.le_refl _
        | 1, _ + 2 => exact a.property.2
        | _ + 2, 0 | _ + 2, 1 => exact False.elim (by omega)
        | _ + 2, _ + 2 => exact TreeR.le_refl _

def BinaryMerges (w : Selector) : Prop :=
    ∀ (m : Mesh) (i : Nat), i ≤ m.n →
    (w m < i ↔ w (split (m.atIndex i)) < 1)

def Merges (w : Selector) : Prop :=
    ∀ (m l : Mesh) (r : Nat → Nat), r 0 = 0 → r l.n = m.n →
    (∀ i j, i ≤ j → r i ≤ r j) →
    (∀ j, j ≤ l.n → m.atIndex (r j) = l.atIndex j) →
    ∀ j, j ≤ l.n → (w m < r j ↔ w l < j)

theorem binary_iff_coherent (w : Selector) : BinaryMerges w ↔ Coherent w := by
    constructor
    · intro h m l i j hi hj e
      rw [h m i hi,h l j hj,e]
    · intro h m i hi
      exact h m (split (m.atIndex i)) i 1 hi (by change 1 ≤ 2; decide) rfl

theorem merges_iff_binary (w : Selector) : Merges w ↔ BinaryMerges w := by
    constructor
    · intro h m i hi
      let r : Nat → Nat := fun j => if j = 0 then 0 else if j = 1 then i else m.n
      have hm : ∀ a b, a ≤ b → r a ≤ r b := by
          intro a b hab
          unfold r
          split <;> split <;> (try split) <;> (try split) <;> omega
      have he : ∀ j, j ≤ (split (m.atIndex i)).n →
          m.atIndex (r j) = (split (m.atIndex i)).atIndex j := by
          intro j hj
          change j ≤ 2 at hj
          match j with
          | 0 => exact m.start
          | 1 => rfl
          | 2 => exact m.finish
          | _ + 3 => exact False.elim (by omega)
      exact h m (split (m.atIndex i)) r rfl rfl hm he 1 (by change 1 ≤ 2; decide)
    · intro h m l r _ hn hm he j hj
      have hr := hm j l.n hj
      rw [hn] at hr
      exact (binary_iff_coherent w).mp h m l (r j) j hr hj (he j hj)

def readCut (w : Selector) (a : Point) : Bool := decide (w (split a) < 1)

theorem read_spec {w : Selector} (hc : Coherent w) : Represents (readCut w) w := by
    intro m i hi
    rw [readCut, decide_eq_true_eq]
    exact (binary_iff_coherent w).mpr hc m i hi

theorem read_normal {w : Selector} (hv : Valid w) (hc : Coherent w) : Normal (readCut w) := by
    have hr := read_spec hc
    constructor
    · have h := hr (split low) 0 (Nat.zero_le _)
      exact Bool.eq_false_iff.mpr (fun e => Nat.not_lt_zero _ (h.mpr e))
    constructor
    · exact (hr (split high) _ (Nat.le_refl _)).mp (hv _).1
    intro a b hab ha
    let m := three a b hab
    have h1 : w m < 1 := (hr m 1 (by change 1 ≤ 3; decide)).mpr ha
    exact (hr m 2 (by change 2 ≤ 3; decide)).mp (Nat.lt_succ_of_lt h1)

def scan (q : Nat → Bool) : Nat → Nat
    | 0 => 0
    | k + 1 => if q k = true then scan q k else k

theorem scan_spec (q : Nat → Bool) (mon : ∀ i j, i ≤ j → q i = true → q j = true)
    (hz : q 0 = false) (n : Nat) (hn : q n = true) :
    ∀ i, i ≤ n → (scan q n < i ↔ q i = true) := by
    induction n with
    | zero => rw [hz] at hn; contradiction
    | succ k ih =>
        intro i hi
        rw [scan]
        by_cases e : q k = true
        · rw [ite_eq_left e]
          by_cases h : i ≤ k
          · exact ih e i h
          · have hh := (ih e k (Nat.le_refl _)).mpr e
            exact ⟨fun _ => mon k i (by omega) e, fun _ => by omega⟩
        · rw [ite_eq_right e]
          constructor
          · intro h
            have he : i = k+1 := by omega
            rwa [he]
          · intro h
            exact Nat.lt_of_not_ge (fun h' => e (mon i k h' h))

def first (s : Point → Bool) (m : Mesh) := scan (s ∘ m.atIndex) m.n

theorem first_spec {s : Point → Bool} (hs : Normal s) : Represents s (first s) := by
    intro m
    apply scan_spec (s ∘ m.atIndex)
    · exact fun i j h => hs.2.2 _ _ (m.mono i j h)
    · rw [Function.comp_apply,m.start,hs.1]
    · rw [Function.comp_apply,m.finish,hs.2.1]

theorem selected_jump {s : Point → Bool} {w : Selector} (hs : Normal s)
    (hr : Represents s w) (m : Mesh) :
    w m < m.n ∧ s (m.atIndex (w m)) = false ∧ s (m.atIndex (w m + 1)) = true := by
    have h := (hr m m.n (Nat.le_refl _)).mpr (by rw [m.finish,hs.2.1])
    refine ⟨h, Bool.eq_false_iff.mpr ?_, (hr m (w m+1) h).mp (Nat.lt_succ_self _)⟩
    exact fun e => Nat.lt_irrefl _ ((hr m _ (Nat.le_of_lt h)).mpr e)

theorem valid_coherent {s : Point → Bool} {w : Selector} (hs : Normal s)
    (hr : Represents s w) : Valid w ∧ Coherent w := by
    constructor
    · intro m
      obtain ⟨h,e,d⟩ := selected_jump hs hr m
      refine ⟨h,fun he => ?_⟩
      rw [Subtype.ext he,d] at e
      contradiction
    · intro m l i j hi hj he
      rw [hr m i hi,hr l j hj,he]

theorem cut_classification (w : Selector) :
    Valid w ∧ Coherent w ↔ Normal (readCut w) ∧ Represents (readCut w) w :=
    ⟨fun h => ⟨read_normal h.1 h.2,read_spec h.2⟩,fun h => valid_coherent h.1 h.2⟩

theorem ordered_first {s : Point → Bool} (hs : Normal s) :
    Valid (first s) ∧ Coherent (first s) := valid_coherent hs (first_spec hs)

theorem recover_winner {w : Selector} (hv : Valid w) (hc : Coherent w) (m : Mesh) :
    w m = first (readCut w) m := by
    have hs := read_normal hv hc
    have hr := first_spec hs
    obtain ⟨hw,_,hw'⟩ := selected_jump hs (read_spec hc) m
    obtain ⟨hf,_,hf'⟩ := selected_jump hs hr m
    exact Nat.le_antisymm (Nat.le_of_lt_succ (((read_spec hc) m _ hf).mpr hf'))
        (Nat.le_of_lt_succ ((hr m _ hw).mpr hw'))

theorem recover_cut {s : Point → Bool} (hs : Normal s) (a : Point) :
    readCut (first s) a = s a := by
    have h : first s (split a) < 1 ↔ s a = true :=
        first_spec hs (split a) 1 (by change 1 ≤ 2; decide)
    unfold readCut
    by_cases e : s a = true
    · exact (decide_eq_true (h.mpr e)).trans e.symm
    · exact (Bool.eq_false_iff.mpr (fun f => e (h.mp (of_decide_eq_true f)))).trans
            (Bool.eq_false_iff.mpr e).symm

def Strict (w : Selector) : Prop :=
    ∀ m : Mesh, (m.atIndex (w m)).val < (m.atIndex (w m+1)).val

def Separated (s : Point → Bool) : Prop :=
    ∀ a b : Point, a.val ≤ b.val → s a = false → s b = true → a.val < b.val

theorem strict_iff_separated {s : Point → Bool} {w : Selector} (hs : Normal s)
    (hr : Represents s w) : Strict w ↔ Separated s := by
    constructor
    · intro hw a b hab ha hb
      let m := three a b hab
      have h1 : ¬ w m < 1 := fun h => Bool.eq_false_iff.mp ha ((hr m 1 (by change 1 ≤ 3; decide)).mp h)
      have h2 : w m < 2 := (hr m 2 (by change 2 ≤ 3; decide)).mpr hb
      have hw' := hw m
      rw [show w m = 1 by omega] at hw'
      exact hw'
    · intro h m
      obtain ⟨_,ha,hb⟩ := selected_jump hs hr m
      exact h _ _ (m.mono _ _ (Nat.le_succ _)) ha hb

end LocalStar.Rootless.CumulativeCut
