import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeCuts

local notation "R" => TreeR QStar
local notation "o" => TreeN.zero
local notation "i₁" => TreeN.succ o
local notation "i₂" => TreeN.succ i₁
local notation "i₃" => TreeN.succ i₂

abbrev Point := {x : R // 𝟘 ≤ x ∧ x ≤ 𝟙}

def low : Point := ⟨𝟘, TreeR.le_refl _, TreeR.le_of_lt TreeR.zero_lt_one⟩
def high : Point := ⟨𝟙, TreeR.le_of_lt TreeR.zero_lt_one, TreeR.le_refl _⟩

structure Mesh where
    n : TreeN
    atIndex : TreeN → Point
    start : atIndex o = low
    finish : atIndex n = high
    mono : ∀ i j, TreeN.PathLE i j → (atIndex i).val ≤ (atIndex j).val

def three (a b : Point) (h : a.val ≤ b.val) : Mesh where
    n := i₃
    atIndex := fun i => match i with
        | [] => low
        | _ :: [] => a
        | _ :: _ :: [] => b
        | _ :: _ :: _ :: _ => high
    start := rfl
    finish := rfl
    mono := by
        intro i j hij
        cases hij with
        | zero_le => exact (fun x : Point => x.property.1) _
        | @succ_le _ k _ _ e =>
            cases e with
            | zero_le =>
                cases k with
                | nil => exact TreeR.le_refl _
                | cons _ l =>
                    cases l with
                    | nil => exact h
                    | cons _ _ => exact a.property.2
            | @succ_le _ l _ _ f =>
                cases f with
                | zero_le =>
                    cases l with
                    | nil => exact TreeR.le_refl _
                    | cons _ _ => exact b.property.2
                | succ_le _ _ _ => exact TreeR.le_refl _

abbrev Selector := Mesh → TreeN

def Valid (w : Selector) : Prop :=
    ∀ m, TreeN.PathLT (w m) m.n ∧ (m.atIndex (w m)).val ≠ (m.atIndex (TreeN.succ (w m))).val

def Coherent (w : Selector) : Prop :=
    ∀ (m l : Mesh) (i j : TreeN), TreeN.PathLE i m.n → TreeN.PathLE j l.n → m.atIndex i = l.atIndex j →
    (TreeN.PathLT (w m) i ↔ TreeN.PathLT (w l) j)

def Normal (s : Point → Bool) : Prop :=
    s low = false ∧ s high = true ∧ ∀ a b : Point, a.val ≤ b.val → s a = true → s b = true

def Represents (s : Point → Bool) (w : Selector) : Prop :=
    ∀ (m : Mesh) (i : TreeN), TreeN.PathLE i m.n → (TreeN.PathLT (w m) i ↔ s (m.atIndex i) = true)

def short {T : Type} (x y z : T) : TreeN → T
    | [] => x
    | _ :: [] => y
    | _ :: _ :: _ => z

theorem short_mono {T : Type} (r : T → T → Prop) (refl : ∀ t, r t t)
    {x y z : T} (hxy : r x y) (hyz : r y z) (hxz : r x z) :
    ∀ i j, TreeN.PathLE i j → r (short x y z i) (short x y z j) := by
    intro i j hij
    cases hij with
    | zero_le =>
        cases j with
        | nil => exact refl _
        | cons _ k =>
            cases k with
            | nil => exact hxy
            | cons _ _ => exact hxz
    | @succ_le _ k _ _ e =>
        cases e with
        | zero_le =>
            cases k with
            | nil => exact refl _
            | cons _ _ => exact hyz
        | succ_le _ _ _ => exact refl _

def split (a : Point) : Mesh where
    n := i₂
    atIndex := short low a high
    start := rfl
    finish := rfl
    mono := short_mono (fun x y : Point => x.val ≤ y.val)
        (fun _ => TreeR.le_refl _) a.property.1 a.property.2 high.property.1

def BinaryMerges (w : Selector) : Prop :=
    ∀ (m : Mesh) (i : TreeN), TreeN.PathLE i m.n →
    (TreeN.PathLT (w m) i ↔ TreeN.PathLT (w (split (m.atIndex i))) i₁)

def Merges (w : Selector) : Prop :=
    ∀ (m l : Mesh) (r : TreeN → TreeN), r o = o → r l.n = m.n →
    (∀ i j, TreeN.PathLE i j → TreeN.PathLE (r i) (r j)) →
    (∀ j, TreeN.PathLE j l.n → m.atIndex (r j) = l.atIndex j) →
    ∀ j, TreeN.PathLE j l.n → (TreeN.PathLT (w m) (r j) ↔ TreeN.PathLT (w l) j)

theorem binary_iff_coherent (w : Selector) : BinaryMerges w ↔ Coherent w := by
    constructor
    · intro h m l i j hi hj e
      rw [h m i hi,h l j hj,e]
    · intro h m i hi
      exact h m (split (m.atIndex i)) i i₁ hi (TreeN.le_succ i₁) rfl

theorem merges_iff_binary (w : Selector) : Merges w ↔ BinaryMerges w := by
    constructor
    · intro h m i hi
      let r := short o i m.n
      have hm : ∀ a b, TreeN.PathLE a b → TreeN.PathLE (r a) (r b) :=
          short_mono TreeN.PathLE TreeN.le_refl (TreeN.zero_le i) hi (TreeN.zero_le m.n)
      have he : ∀ j, TreeN.PathLE j (split (m.atIndex i)).n →
          m.atIndex (r j) = (split (m.atIndex i)).atIndex j := by
          intro j _
          cases j with
          | nil => exact m.start
          | cons _ k =>
              cases k with
              | nil => rfl
              | cons _ _ => exact m.finish
      exact h m (split (m.atIndex i)) r rfl rfl hm he i₁ (TreeN.le_succ i₁)
    · intro h m l r _ hn hm he j hj
      have hr := hm j l.n hj
      rw [hn] at hr
      exact (binary_iff_coherent w).mp h m l (r j) j hr hj (he j hj)

def readCut (w : Selector) (a : Point) : Bool := decide (TreeN.PathLT (w (split a)) i₁)

theorem read_spec {w : Selector} (hc : Coherent w) : Represents (readCut w) w := by
    intro m i hi
    rw [readCut,decide_eq_true_eq]
    exact (binary_iff_coherent w).mpr hc m i hi

theorem read_normal {w : Selector} (hv : Valid w) (hc : Coherent w) : Normal (readCut w) := by
    have hr := read_spec hc
    constructor
    · have h := hr (split low) o (TreeN.zero_le _)
      exact Bool.eq_false_iff.mpr (fun e => TreeN.not_lt_zero _ (h.mpr e))
    constructor
    · exact (hr (split high) _ (TreeN.le_refl _)).mp (hv _).1
    intro a b hab ha
    let m := three a b hab
    have h₁ : TreeN.PathLT (w m) i₁ :=
        (hr m i₁ (TreeN.le_trans (TreeN.le_succ i₁) (TreeN.le_succ i₂))).mpr ha
    exact (hr m i₂ (TreeN.le_succ i₂)).mp (TreeN.lt_of_lt_of_le h₁ (TreeN.le_succ i₁))

def scan (q : TreeN → Bool) : TreeN → TreeN
    | [] => o
    | _ :: k => if q k = true then scan q k else k

theorem scan_spec (q : TreeN → Bool) (mon : ∀ i j, TreeN.PathLE i j → q i = true → q j = true)
    (hz : q o = false) (n : TreeN) (hn : q n = true) :
    ∀ i, TreeN.PathLE i n → (TreeN.PathLT (scan q n) i ↔ q i = true) := by
    induction n with
    | nil =>
        change q o = true at hn
        rw [hz] at hn
        contradiction
    | cons c k ih =>
        cases c
        intro i hi
        change TreeN.PathLE i (TreeN.succ k) at hi
        rw [scan]
        by_cases e : q k = true
        · rw [ite_eq_left e]
          rcases TreeN.le_or_lt i k with h|h
          · exact ih e i h
          · have hh := (ih e k (TreeN.le_refl _)).mpr e
            exact ⟨fun _ => mon k i (TreeN.le_of_lt h) e,fun _ => TreeN.lt_trans hh h⟩
        · rw [ite_eq_right e]
          constructor
          · intro h
            have he := TreeN.le_antisymm hi (TreeN.succ_le_of_lt h)
            rw [he]
            exact hn
          · intro h
            rcases TreeN.le_or_lt i k with he|he
            · exact (e (mon i k he h)).elim
            · exact he

def first (s : Point → Bool) (m : Mesh) := scan (s ∘ m.atIndex) m.n

theorem first_spec {s : Point → Bool} (hs : Normal s) : Represents s (first s) := by
    intro m
    apply scan_spec (s ∘ m.atIndex)
    · exact fun i j h => hs.2.2 _ _ (m.mono i j h)
    · rw [Function.comp_apply,m.start,hs.1]
    · rw [Function.comp_apply,m.finish,hs.2.1]

theorem selected_jump {s : Point → Bool} {w : Selector} (hs : Normal s)
    (hr : Represents s w) (m : Mesh) :
    TreeN.PathLT (w m) m.n ∧ s (m.atIndex (w m)) = false ∧ s (m.atIndex (TreeN.succ (w m))) = true := by
    have h := (hr m m.n (TreeN.le_refl _)).mpr (by rw [m.finish,hs.2.1])
    refine ⟨h, Bool.eq_false_iff.mpr ?_,
        (hr m (TreeN.succ (w m)) (TreeN.succ_le_of_lt h)).mp (TreeN.lt_succ_self _)⟩
    exact fun e => TreeN.lt_irrefl _ ((hr m _ (TreeN.le_of_lt h)).mpr e)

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
    exact TreeN.le_antisymm (TreeN.le_of_lt_succ (((read_spec hc) m _ (TreeN.succ_le_of_lt hf)).mpr hf'))
        (TreeN.le_of_lt_succ ((hr m _ (TreeN.succ_le_of_lt hw)).mpr hw'))

theorem recover_cut {s : Point → Bool} (hs : Normal s) (a : Point) :
    readCut (first s) a = s a := by
    have h : TreeN.PathLT (first s (split a)) i₁ ↔ s a = true :=
        first_spec hs (split a) i₁ (TreeN.le_succ i₁)
    unfold readCut
    by_cases e : s a = true
    · exact (decide_eq_true (h.mpr e)).trans e.symm
    · exact (Bool.eq_false_iff.mpr (fun f => e (h.mp (of_decide_eq_true f)))).trans
            (Bool.eq_false_iff.mpr e).symm

def Strict (w : Selector) : Prop :=
    ∀ m : Mesh, (m.atIndex (w m)).val < (m.atIndex (TreeN.succ (w m))).val

def Separated (s : Point → Bool) : Prop :=
    ∀ a b : Point, a.val ≤ b.val → s a = false → s b = true → a.val < b.val

theorem strict_iff_separated {s : Point → Bool} {w : Selector} (hs : Normal s)
    (hr : Represents s w) : Strict w ↔ Separated s := by
    constructor
    · intro hw a b hab ha hb
      let m := three a b hab
      have h₁ : ¬ TreeN.PathLT (w m) i₁ := fun h =>
          Bool.eq_false_iff.mp ha ((hr m i₁ (TreeN.le_trans (TreeN.le_succ i₁) (TreeN.le_succ i₂))).mp h)
      have h₂ : TreeN.PathLT (w m) i₂ := (hr m i₂ (TreeN.le_succ i₂)).mpr hb
      have hw' := hw m
      rw [TreeN.le_antisymm (TreeN.le_of_lt_succ h₂) (TreeN.le_of_not_lt h₁)] at hw'
      exact hw'
    · intro h m
      obtain ⟨_,ha,hb⟩ := selected_jump hs hr m
      exact h _ _ (m.mono _ _ (TreeN.le_succ _)) ha hb

end LocalStar.Rootless.NativeCuts
