module

public import LocalStar.PrefixMorphisms

@[expose] public section

/-!
# Task 27 — Route A: the rooted tree of nonzero idempotents

Source dependencies: `LocalStar.PrefixMorphisms` (hence only `LocalStar.ScalarFreePrefix` and the
primitive word infrastructure).

**The two word orientations.**  The Foundation stores the most recent step at the head of a word;
the growth parent relation is `Word.IsParent w (c :: w)`.  The idempotent order of `PrefixPartial`
compares **left prefixes** of the stored words: `pair u u ≤ pair v v ↔ ∃ z, u = appL v z`
(`idem_le_iff`).  Its immediate-predecessor relation therefore removes the **last stored symbol**
(`PrefParent v (appL v [c])`), while the growth parent removes the **first stored symbol** (the
head).  For `u = [c, d]` with `c ≠ d`: growth parent `[d]`, idempotent predecessor `[c]`
(`orientation_test`).  For `b = 1` the two relations coincide literally (`orientation_unary`);
for `b = 0` both are empty (`orientation_arity_zero`).

* Carrier `EStar b` (nonzero idempotents; `zero` excluded), order `ILE p q :↔ mulP p q = p`
  (E1–E8), cover relation `ICovers` (C1–C6), algebraic chain depth `IDepth` via the unique cover
  path `CoverPath` (D1–D6), least common upper bound `IsLCUB` and the longest common prefix `lcp`
  (A1–A8), the first reconstruction theorem (T1–T7) and the explicit reversal bridge
  `reverseWord` (V1–V6).
-/

open TreeN ListOps

namespace LocalStar

/-! ## Word-level prefix relations and word reversal -/

namespace PrefixWord

variable {α : Type}

/-- The **prefix-orientation parent**: `u` is `v` with one symbol appended at the far (last) end
of the stored list. -/
def PrefParent (v u : Word α) : Prop := ∃ c, u = appL v [c]

/-- The **prefix-orientation ancestry**: `v` is a left prefix of `u`. -/
def PrefDesc (v u : Word α) : Prop := ∃ z, u = appL v z

theorem appL_snoc_cons (v : Word α) (c : α) (z : Word α) : appL (appL v [c]) z = appL v (c :: z) := by
  rw [appL_assoc]
  rfl

/-- Every nonempty word has a last symbol. -/
theorem snoc_exists : (u : Word α) → u ≠ [] → ∃ v c, u = appL v [c]
  | [], h => absurd rfl h
  | a :: [], _ => ⟨[], a, rfl⟩
  | a :: x :: u, _ => by
    obtain ⟨v, c, hv⟩ := snoc_exists (x :: u) (fun e => nomatch e)
    exact ⟨a :: v, c, by rw [hv]; rfl⟩

theorem snoc_ne_nil (v : Word α) (c : α) : appL v [c] ≠ [] := by
  cases v with
  | nil => exact fun e => nomatch e
  | cons a v => exact fun e => nomatch e

/-- Unique decomposition `u = appL v [c]`. -/
theorem snoc_inj : (v v' : Word α) → {c c' : α} → appL v [c] = appL v' [c'] → v = v' ∧ c = c'
  | [], [], _, _, h => by
    injection h with h1 _
    exact ⟨rfl, h1⟩
  | [], a :: v', _, _, h => by
    injection h with _ h2
    exact absurd h2.symm (snoc_ne_nil v' _)
  | a :: v, [], _, _, h => by
    injection h with _ h2
    exact absurd h2 (snoc_ne_nil v _)
  | a :: v, a' :: v', _, _, h => by
    injection h with h1 h2
    obtain ⟨e1, e2⟩ := snoc_inj v v' h2
    exact ⟨by rw [h1, e1], e2⟩

theorem appL_left_cancel' {u v w : Word α} (h : appL u v = appL u w) : v = w :=
  WordAlg.appL_left_cancel h

theorem appL_eq_nil_left {s t : Word α} (h : appL s t = []) : s = [] :=
  (WordAlg.appL_eq_nil_both h).1

theorem appL_eq_nil_right {s t : Word α} (h : appL s t = []) : t = [] :=
  (WordAlg.appL_eq_nil_both h).2

/-- A one-letter word is not a concatenation of two nonempty words. -/
theorem single_not_split {c : α} {t s : Word α} (h : [c] = appL t s) (ht : t ≠ []) : s = [] := by
  cases t with
  | nil => exact absurd rfl ht
  | cons a t =>
    injection h with _ h2
    exact appL_eq_nil_right h2.symm

theorem prefDesc_refl (u : Word α) : PrefDesc u u := ⟨[], (appL_nil u).symm⟩

theorem prefDesc_trans {x y z : Word α} (h1 : PrefDesc x y) (h2 : PrefDesc y z) : PrefDesc x z := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  exact ⟨appL s t, by rw [ht, hs, appL_assoc]⟩

theorem prefDesc_antisymm {x y : Word α} (h1 : PrefDesc x y) (h2 : PrefDesc y x) : x = y := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  have e : appL x (appL s t) = appL x [] := by rw [← appL_assoc, ← hs, ← ht, appL_nil]
  have e2 := appL_eq_nil_left (WordAlg.appL_left_cancel e)
  rw [hs, e2, appL_nil]

theorem prefDesc_nil (u : Word α) : PrefDesc [] u := ⟨u, rfl⟩

theorem prefParent_prefDesc {v u : Word α} (h : PrefParent v u) : PrefDesc v u :=
  let ⟨c, hc⟩ := h
  ⟨[c], hc⟩

/-- **Word reversal** (explicit structural recursion; the existing reversal `revA` lives in a
history module outside the admissible low dependency scope). -/
def reverseWord : Word α → Word α
  | [] => []
  | a :: w => appL (reverseWord w) [a]

theorem reverse_nil : reverseWord ([] : Word α) = [] := rfl

theorem reverse_cons (a : α) (w : Word α) : reverseWord (a :: w) = appL (reverseWord w) [a] := rfl

/-- **Reversal is an anti-homomorphism of concatenation**. -/
theorem reverse_appL : (u v : Word α) → reverseWord (appL u v) = appL (reverseWord v) (reverseWord u)
  | [], v => (appL_nil _).symm
  | a :: u, v => by
    show appL (reverseWord (appL u v)) [a] = appL (reverseWord v) (appL (reverseWord u) [a])
    rw [reverse_appL u v, appL_assoc]

theorem reverse_snoc (v : Word α) (c : α) : reverseWord (appL v [c]) = c :: reverseWord v := by
  rw [reverse_appL]
  rfl

/-- **V1**: reversal is involutive. -/
theorem reverse_reverse : (w : Word α) → reverseWord (reverseWord w) = w
  | [] => rfl
  | a :: w => by
    rw [reverse_cons, reverse_snoc, reverse_reverse w]

/-- **V2**: reversal preserves depth. -/
theorem depth_reverse : (w : Word α) → Word.depth (reverseWord w) = Word.depth w
  | [] => rfl
  | a :: w => by
    rw [reverse_cons, WordAlg.depth_appL, depth_reverse w]
    exact TreeN.add_one _

/-- **V3**: reversal is injective (and surjective, being involutive). -/
theorem reverse_injective {u v : Word α} (h : reverseWord u = reverseWord v) : u = v := by
  rw [← reverse_reverse u, h, reverse_reverse]

theorem reverse_surjective (w : Word α) : ∃ u, reverseWord u = w := ⟨reverseWord w, reverse_reverse w⟩

/-- **V4**: reversal converts the prefix parent relation into the original growth parent
relation. -/
theorem prefParent_iff_isParent_reverse (v u : Word α) :
    PrefParent v u ↔ Word.IsParent (reverseWord v) (reverseWord u) := by
  constructor
  · intro ⟨c, hc⟩
    exact ⟨c, by rw [hc, reverse_snoc]⟩
  · intro ⟨c, hc⟩
    refine ⟨c, reverse_injective ?_⟩
    rw [hc, reverse_snoc]

theorem isParent_iff_prefParent_reverse (v u : Word α) :
    Word.IsParent v u ↔ PrefParent (reverseWord v) (reverseWord u) := by
  rw [prefParent_iff_isParent_reverse, reverse_reverse, reverse_reverse]

/-- Reversal converts prefix ancestry into the original descendant relation. -/
theorem prefDesc_iff_isDesc_reverse (v u : Word α) :
    PrefDesc v u ↔ Word.IsDesc (reverseWord v) (reverseWord u) := by
  constructor
  · intro ⟨z, hz⟩
    exact ⟨reverseWord z, by rw [hz, reverse_appL]⟩
  · intro ⟨l, hl⟩
    refine ⟨reverseWord l, reverse_injective ?_⟩
    rw [hl, reverse_appL, reverse_reverse]

/-- **Reversal is not a homomorphism with the same argument order** (two distinct letters). -/
theorem reverse_not_hom {c d : α} (h : c ≠ d) :
    reverseWord (appL [c] [d]) ≠ appL (reverseWord [c]) (reverseWord [d]) := fun e => by
  have e' : d :: c :: [] = c :: d :: [] := e
  injection e' with e1 _
  exact h e1.symm

/-- **Unary alphabets**: reversal is the identity. -/
theorem reverse_unary (htriv : ∀ a c : α, a = c) (w : Word α) : reverseWord w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [reverse_cons, ih]
    exact WordAlg.appL_comm_iff.mpr htriv w [a]

/-- The longest common left prefix. -/
def lcp [DecidableEq α] : Word α → Word α → Word α
  | a :: u, c :: v => if a = c then a :: lcp u v else []
  | [], _ => []
  | _ :: _, [] => []

/-- **The longest common prefix**: `w` is a prefix of `lcp u v` iff it is a prefix of both. -/
theorem prefDesc_lcp_iff [DecidableEq α] : (w u v : Word α) →
    PrefDesc w (lcp u v) ↔ PrefDesc w u ∧ PrefDesc w v
  | [], u, v => ⟨fun _ => ⟨prefDesc_nil u, prefDesc_nil v⟩, fun _ => prefDesc_nil _⟩
  | a :: w, [], v => ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨⟨_, h⟩, _⟩ => nomatch h⟩
  | a :: w, x :: u, [] => ⟨fun ⟨_, h⟩ => (nomatch h), fun ⟨_, ⟨_, h⟩⟩ => nomatch h⟩
  | a :: w, x :: u, y :: v => by
    show PrefDesc (a :: w) (if x = y then x :: lcp u v else []) ↔ _
    cases (inferInstance : Decidable (x = y)) with
    | isTrue hxy =>
      rw [ite_eq_left hxy]
      constructor
      · intro ⟨z, hz⟩
        injection hz with h1 h2
        obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := (prefDesc_lcp_iff w u v).mp ⟨z, h2⟩
        exact ⟨⟨s, by rw [h1, hs]; rfl⟩, ⟨t, by rw [← hxy, h1, ht]; rfl⟩⟩
      · intro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
        injection hs with h1 h2
        injection ht with _ h4
        obtain ⟨z, hz⟩ := (prefDesc_lcp_iff w u v).mpr ⟨⟨s, h2⟩, ⟨t, h4⟩⟩
        exact ⟨z, by rw [h1, hz]; rfl⟩
    | isFalse hxy =>
      rw [ite_eq_right hxy]
      constructor
      · intro ⟨_, h⟩
        exact nomatch h
      · intro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
        injection hs with h1 _
        injection ht with h3 _
        exact absurd (h1.trans h3.symm) hxy

theorem lcp_prefDesc_left [DecidableEq α] (u v : Word α) : PrefDesc (lcp u v) u :=
  ((prefDesc_lcp_iff _ u v).mp (prefDesc_refl _)).1

theorem lcp_prefDesc_right [DecidableEq α] (u v : Word α) : PrefDesc (lcp u v) v :=
  ((prefDesc_lcp_iff _ u v).mp (prefDesc_refl _)).2

end PrefixWord

namespace PrefixPartial

open PrefixWord

variable {b : TreeN}

/-! ## The mandatory orientation test -/

/-- In the growth tree the parent of `[c, d]` is `[d]`. -/
theorem growth_parent_two (c d : Child b) : Word.IsParent [d] [c, d] := ⟨c, rfl⟩

/-- In the prefix orientation the parent of `[c, d]` is `[c]`. -/
theorem prefix_parent_two (c d : Child b) : PrefParent [c] [c, d] := ⟨d, rfl⟩

theorem growth_not_prefix {c d : Child b} (h : c ≠ d) : ¬ PrefParent [d] [c, d] := fun ⟨e, he⟩ => by
  injection he with h1 _
  exact h h1

theorem prefix_not_growth {c d : Child b} (h : c ≠ d) : ¬ Word.IsParent [c] [c, d] := fun ⟨e, he⟩ => by
  injection he with _ h2
  injection h2 with h3 _
  exact h h3.symm

/-- **`b = 0`**: the only word is the root; neither parent relation has an edge. -/
theorem orientation_arity_zero (v u : Word (Child TreeN.zero)) :
    ¬ Word.IsParent v u ∧ ¬ PrefParent v u :=
  ⟨fun ⟨c, _⟩ => Child.zero_empty c, fun ⟨c, _⟩ => Child.zero_empty c⟩

/-- **`b = 1`**: the two parent relations coincide literally (reversal is the identity). -/
theorem orientation_unary_words (v u : Word (Child TreeN.one)) :
    Word.IsParent v u ↔ PrefParent v u := by
  have htriv : ∀ a c : Child TreeN.one, a = c := fun a c =>
    (Child.one_unique a).trans (Child.one_unique c).symm
  rw [isParent_iff_prefParent_reverse, reverse_unary htriv, reverse_unary htriv]

/-! ## E. The carrier `EStar b` and the idempotent order -/

/-- A nonzero idempotent. -/
def NZIdem (p : PrefixPartial b) : Prop := IsIdem p ∧ p ≠ zero

/-- **The carrier of the reconstructed tree**: nonzero idempotents (`zero` excluded). -/
structure EStar (b : TreeN) where
  val : PrefixPartial b
  nz : NZIdem val

theorem EStar.ext {e f : EStar b} (h : e.val = f.val) : e = f := by
  cases e
  cases f
  cases h
  rfl

/-- The idempotent order `p ≤ q :↔ p q = p`. -/
def ILE (p q : PrefixPartial b) : Prop := mulP p q = p

/-- Strict order. -/
def ILT (p q : PrefixPartial b) : Prop := ILE p q ∧ p ≠ q

/-- The order on `EStar b`. -/
def ELE (e f : EStar b) : Prop := ILE e.val f.val

theorem nzIdem_pair (u : Word (Child b)) : NZIdem (pair u u) := ⟨idem_pair_self u, pair_ne_zero u u⟩

theorem nzIdem_one : NZIdem (one : PrefixPartial b) := nzIdem_pair []

theorem nzIdem_iff (p : PrefixPartial b) : NZIdem p ↔ ∃ u, p = pair u u :=
  ⟨fun ⟨hi, hz⟩ => idem_nonzero_form hi hz, fun ⟨u, hu⟩ => by rw [hu]; exact nzIdem_pair u⟩

/-- **E1**. -/
theorem ile_refl {p : PrefixPartial b} (h : IsIdem p) : ILE p p := h

/-- **E2**. -/
theorem ile_antisymm {p q : PrefixPartial b} (hp : IsIdem p) (hq : IsIdem q) (h1 : ILE p q)
    (h2 : ILE q p) : p = q := by
  have e : mulP p q = mulP q p := idem_comm hp hq
  unfold ILE at h1 h2
  rw [← h1, e, h2]

/-- **E3**. -/
theorem ile_trans {p q r : PrefixPartial b} (h1 : ILE p q) (h2 : ILE q r) : ILE p r := by
  unfold ILE at h1 h2 ⊢
  rw [← h1, mulP_assoc, h2]

/-- **E4** (greatest): every element lies below `one`. -/
theorem ile_one (p : PrefixPartial b) : ILE p one := mulP_one p

/-- **E4** (uniqueness of the greatest element). -/
theorem greatest_unique {g : PrefixPartial b} (h : ∀ e, NZIdem e → ILE e g) : g = one := by
  have h1 := h one nzIdem_one
  unfold ILE at h1
  rw [← h1, one_mulP]

/-- The diagonal word of an element (`[]` for `zero`). -/
def diagWord : PrefixPartial b → Word (Child b)
  | zero => []
  | pair u _ => u

/-- The vertex labelled by a word. -/
def wordE (u : Word (Child b)) : EStar b := ⟨pair u u, nzIdem_pair u⟩

/-- The word label of a vertex. -/
def eWord (e : EStar b) : Word (Child b) := diagWord e.val

/-- **E5**: every nonzero idempotent is `pair u u` for a unique `u`. -/
theorem nzIdem_unique_word {p : PrefixPartial b} (h : NZIdem p) :
    ∃ u, p = pair u u ∧ ∀ u', p = pair u' u' → u' = u := by
  obtain ⟨u, hu⟩ := (nzIdem_iff p).mp h
  exact ⟨u, hu, fun u' hu' => (pair_inj (hu'.symm.trans hu)).1⟩

theorem eWord_spec (e : EStar b) : e.val = pair (eWord e) (eWord e) := by
  obtain ⟨u, hu⟩ := (nzIdem_iff e.val).mp e.nz
  unfold eWord
  rw [hu]
  rfl

/-- **E6**: `u ↦ pair u u` is a bijection onto `EStar b`. -/
theorem eWord_wordE (u : Word (Child b)) : eWord (wordE u) = u := rfl

theorem wordE_eWord (e : EStar b) : wordE (eWord e) = e := EStar.ext (eWord_spec e).symm

theorem wordE_injective {u v : Word (Child b)} (h : wordE u = wordE v) : u = v := by
  rw [← eWord_wordE u, h, eWord_wordE]

/-- **E7**: the order is the left-prefix relation of the stored words. -/
theorem ile_pair_iff (u v : Word (Child b)) : ILE (pair u u) (pair v v) ↔ PrefDesc v u :=
  idem_le_iff u v

theorem ele_wordE_iff (u v : Word (Child b)) : ELE (wordE u) (wordE v) ↔ PrefDesc v u :=
  idem_le_iff u v

theorem ilt_pair_iff (u v : Word (Child b)) :
    ILT (pair u u) (pair v v) ↔ ∃ z, z ≠ [] ∧ u = appL v z := by
  constructor
  · intro ⟨h1, h2⟩
    obtain ⟨z, hz⟩ := (ile_pair_iff u v).mp h1
    refine ⟨z, fun e => h2 ?_, hz⟩
    rw [hz, e, appL_nil]
  · intro ⟨z, hz, hu⟩
    refine ⟨(ile_pair_iff u v).mpr ⟨z, hu⟩, fun e => hz ?_⟩
    have e1 := (pair_inj e).1
    apply appL_eq_nil_left (t := [])
    apply WordAlg.appL_left_cancel (u := v)
    rw [appL_nil, appL_nil, ← hu, e1]

/-- **E8**: isomorphisms preserve nonzero idempotents and the order (both directions). -/
theorem PIso.fwd_nzIdem {b' : TreeN} (φ : PIso b b') {p : PrefixPartial b} (h : NZIdem p) :
    NZIdem (φ.fwd p) := ⟨φ.fwd_idem h.1, φ.fwd_ne_zero h.2⟩

theorem PIso.fwd_nzIdem_iff {b' : TreeN} (φ : PIso b b') (p : PrefixPartial b) :
    NZIdem (φ.fwd p) ↔ NZIdem p := by
  constructor
  · intro h
    have h' := φ.symm.fwd_nzIdem h
    rw [show φ.symm.fwd (φ.fwd p) = p from φ.bf p] at h'
    exact h'
  · exact φ.fwd_nzIdem

theorem PIso.ile_iff {b' : TreeN} (φ : PIso b b') (p q : PrefixPartial b) :
    ILE (φ.fwd p) (φ.fwd q) ↔ ILE p q := by
  unfold ILE
  rw [← φ.mul]
  exact ⟨φ.fwd_injective, fun h => by rw [h]⟩

theorem PIso.ilt_iff {b' : TreeN} (φ : PIso b b') (p q : PrefixPartial b) :
    ILT (φ.fwd p) (φ.fwd q) ↔ ILT p q :=
  ⟨fun ⟨h1, h2⟩ => ⟨(φ.ile_iff p q).mp h1, fun e => h2 (by rw [e])⟩,
    fun ⟨h1, h2⟩ => ⟨(φ.ile_iff p q).mpr h1, fun e => h2 (φ.fwd_injective e)⟩⟩

/-! ## C. The cover relation -/

/-- `ICovers p q`: `q` is the immediate predecessor of `p` among the nonzero idempotents. -/
def ICovers (p q : PrefixPartial b) : Prop :=
  NZIdem p ∧ NZIdem q ∧ ILT p q ∧ ∀ g, NZIdem g → ILT p g → ILT g q → False

/-- **C4**: covers are exactly the deletion of the **last stored symbol**. -/
theorem covers_pair_iff (u v : Word (Child b)) : ICovers (pair u u) (pair v v) ↔ PrefParent v u := by
  constructor
  · intro ⟨_, _, hlt, hmin⟩
    obtain ⟨z, hz, hu⟩ := (ilt_pair_iff u v).mp hlt
    cases z with
    | nil => exact absurd rfl hz
    | cons c z' =>
      cases z' with
      | nil => exact ⟨c, hu⟩
      | cons d z'' =>
        exfalso
        apply hmin (pair (appL v [c]) (appL v [c])) (nzIdem_pair _)
        · refine (ilt_pair_iff u _).mpr ⟨d :: z'', (fun e => nomatch e), ?_⟩
          rw [hu, appL_snoc_cons]
        · exact (ilt_pair_iff _ v).mpr ⟨[c], (fun e => nomatch e), rfl⟩
  · intro ⟨c, hc⟩
    refine ⟨nzIdem_pair u, nzIdem_pair v, (ilt_pair_iff u v).mpr ⟨[c], (fun e => nomatch e), hc⟩,
      fun g hg h1 h2 => ?_⟩
    obtain ⟨w, hw⟩ := (nzIdem_iff g).mp hg
    rw [hw] at h1 h2
    obtain ⟨s, hs, hus⟩ := (ilt_pair_iff u w).mp h1
    obtain ⟨t, ht, hwt⟩ := (ilt_pair_iff w v).mp h2
    have e : appL v [c] = appL v (appL t s) := by rw [← hc, hus, hwt, appL_assoc]
    exact hs (single_not_split (WordAlg.appL_left_cancel e) ht)

theorem covers_nz_left {p q : PrefixPartial b} (h : ICovers p q) : NZIdem p := h.1

theorem covers_nz_right {p q : PrefixPartial b} (h : ICovers p q) : NZIdem q := h.2.1

/-- **A8**: the immediate descendants of `pair v v` are exactly the `pair (appL v [c])`. -/
theorem covers_iff_child {p : PrefixPartial b} (v : Word (Child b)) :
    ICovers p (pair v v) ↔ ∃ c : Child b, p = pair (appL v [c]) (appL v [c]) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (nzIdem_iff p).mp h.1
    rw [hu] at h
    obtain ⟨c, hc⟩ := (covers_pair_iff u v).mp h
    exact ⟨c, by rw [hu, hc]⟩
  · intro ⟨c, hc⟩
    rw [hc]
    exact (covers_pair_iff _ v).mpr ⟨c, rfl⟩

theorem child_injective (v : Word (Child b)) {c d : Child b}
    (h : (pair (appL v [c]) (appL v [c]) : PrefixPartial b) = pair (appL v [d]) (appL v [d])) :
    c = d :=
  (snoc_inj v v (pair_inj h).1).2

/-- **C1**: every nonzero idempotent other than `one` has a predecessor. -/
theorem exists_pred {p : PrefixPartial b} (h : NZIdem p) (h1 : p ≠ one) : ∃ q, ICovers p q := by
  obtain ⟨u, hu⟩ := (nzIdem_iff p).mp h
  have hne : u ≠ [] := fun e => h1 (by rw [hu, e]; rfl)
  obtain ⟨v, c, hv⟩ := snoc_exists u hne
  exact ⟨pair v v, by rw [hu]; exact (covers_pair_iff u v).mpr ⟨c, hv⟩⟩

/-- **C2**: the predecessor is unique. -/
theorem pred_unique {p q q' : PrefixPartial b} (h : ICovers p q) (h' : ICovers p q') : q = q' := by
  obtain ⟨u, hu⟩ := (nzIdem_iff p).mp h.1
  obtain ⟨v, hv⟩ := (nzIdem_iff q).mp h.2.1
  obtain ⟨v', hv'⟩ := (nzIdem_iff q').mp h'.2.1
  rw [hu, hv] at h
  rw [hu, hv'] at h'
  obtain ⟨c, hc⟩ := (covers_pair_iff u v).mp h
  obtain ⟨c', hc'⟩ := (covers_pair_iff u v').mp h'
  rw [hv, hv', (snoc_inj v v' (hc.symm.trans hc')).1]

/-- **C3**: `one` has no predecessor. -/
theorem one_no_pred (q : PrefixPartial b) : ¬ ICovers one q := fun ⟨_, _, ⟨h1, h2⟩, _⟩ => by
  unfold ILE at h1
  rw [one_mulP] at h1
  exact h2 h1.symm

/-- **C5**: covers are preserved and reflected by isomorphisms. -/
theorem PIso.covers_iff {b' : TreeN} (φ : PIso b b') (p q : PrefixPartial b) :
    ICovers (φ.fwd p) (φ.fwd q) ↔ ICovers p q := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨(φ.fwd_nzIdem_iff p).mp h1, (φ.fwd_nzIdem_iff q).mp h2, (φ.ilt_iff p q).mp h3,
      fun g hg a1 a2 => h4 (φ.fwd g) (φ.fwd_nzIdem hg) ((φ.ilt_iff p g).mpr a1)
        ((φ.ilt_iff g q).mpr a2)⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨φ.fwd_nzIdem h1, φ.fwd_nzIdem h2, (φ.ilt_iff p q).mpr h3, fun g hg a1 a2 => ?_⟩
    rw [← φ.fb g] at hg a1 a2
    exact h4 (φ.bwd g) ((φ.fwd_nzIdem_iff _).mp hg) ((φ.ilt_iff p _).mp a1) ((φ.ilt_iff _ q).mp a2)

/-! ## C6 / D. Cover paths and the algebraic depth -/

/-- `CoverPath p l`: `l` lists the strict predecessors of `p` (nearest first), each covering
step being an `ICovers`, ending at `one`. -/
inductive CoverPath : PrefixPartial b → List (PrefixPartial b) → Prop
  | root : CoverPath one []
  | step {p q : PrefixPartial b} {l : List (PrefixPartial b)} :
      CoverPath q l → ICovers p q → CoverPath p (q :: l)

/-- Algebraic depth: the length (in `TreeN`) of a cover path from `p` up to `one`. -/
def IDepth (p : PrefixPartial b) (n : TreeN) : Prop := ∃ l, CoverPath p l ∧ Word.depth l = n

theorem coverPath_extend : (w v : Word (Child b)) → (l : List (PrefixPartial b)) →
    CoverPath (pair v v) l → ∃ l', CoverPath (pair (appL v w) (appL v w)) l' ∧
      Word.depth l' = Word.depth l + Word.depth w
  | [], v, l, h => ⟨l, by rw [appL_nil]; exact h, (TreeN.add_zero _).symm⟩
  | c :: w, v, l, h => by
    have h1 : CoverPath (pair (appL v [c]) (appL v [c])) (pair v v :: l) :=
      CoverPath.step h ((covers_pair_iff _ v).mpr ⟨c, rfl⟩)
    obtain ⟨l', hl', hd⟩ := coverPath_extend w (appL v [c]) _ h1
    refine ⟨l', by rw [← appL_snoc_cons]; exact hl', ?_⟩
    rw [hd]
    show succ (Word.depth l) + Word.depth w = Word.depth l + succ (Word.depth w)
    rw [TreeN.add_succ]
    rfl

/-- **D5 (existence)**: every nonzero idempotent has a finite cover path to `one`. -/
theorem coverPath_exists {p : PrefixPartial b} (h : NZIdem p) : ∃ l, CoverPath p l := by
  obtain ⟨u, hu⟩ := (nzIdem_iff p).mp h
  obtain ⟨l, hl, _⟩ := coverPath_extend u [] [] CoverPath.root
  exact ⟨l, by rw [hu]; exact hl⟩

/-- **D6 (uniqueness)**: the cover path is unique. -/
theorem coverPath_unique {p : PrefixPartial b} {l l' : List (PrefixPartial b)} (h : CoverPath p l)
    (h' : CoverPath p l') : l = l' := by
  induction h generalizing l' with
  | root =>
    cases h' with
    | root => rfl
    | step _ hc => exact absurd hc (one_no_pred _)
  | step hq hc ih =>
    cases h' with
    | root => exact absurd hc (one_no_pred _)
    | step hq' hc' =>
      have e := pred_unique hc hc'
      subst e
      rw [ih hq']

/-- **C6**: every cover path from `one` to `pair u u` has exactly `Word.depth u` steps. -/
theorem coverPath_depth {p : PrefixPartial b} {l : List (PrefixPartial b)} (h : CoverPath p l) :
    ∀ u, p = pair u u → Word.depth l = Word.depth u := by
  induction h with
  | root =>
    intro u hu
    rw [(pair_inj hu).1.symm]
    rfl
  | step hq hc ih =>
    intro u hu
    obtain ⟨v, hv⟩ := (nzIdem_iff _).mp hc.2.1
    rw [hu, hv] at hc
    obtain ⟨c, hcu⟩ := (covers_pair_iff u v).mp hc
    rw [hcu, WordAlg.depth_appL, ← ih v hv]
    exact (TreeN.add_one _).symm

/-- **D3**: the algebraic depth of `pair u u` is `Word.depth u` (the equality uses the concrete
word presentation; `IDepth` itself is defined from the cover relation only). -/
theorem iDepth_pair_iff (u : Word (Child b)) (n : TreeN) : IDepth (pair u u) n ↔ n = Word.depth u := by
  constructor
  · intro ⟨l, hl, hn⟩
    rw [← hn]
    exact coverPath_depth hl u rfl
  · intro hn
    obtain ⟨l, hl, hd⟩ := coverPath_extend u [] [] CoverPath.root
    exact ⟨l, hl, hd.trans hn.symm⟩

/-- **D1**. -/
theorem iDepth_one_iff (n : TreeN) : IDepth (one : PrefixPartial b) n ↔ n = TreeN.zero :=
  iDepth_pair_iff [] n

/-- **D2**: covering increases the depth by one. -/
theorem iDepth_covers {p q : PrefixPartial b} {n : TreeN} (hc : ICovers p q) (hq : IDepth q n) :
    IDepth p (succ n) :=
  let ⟨l, hl, hn⟩ := hq
  ⟨q :: l, CoverPath.step hl hc, by rw [← hn]; rfl⟩

/-- The algebraic depth is a function on `EStar`. -/
theorem iDepth_exists_unique {p : PrefixPartial b} (h : NZIdem p) :
    ∃ n, IDepth p n ∧ ∀ m, IDepth p m → m = n := by
  obtain ⟨u, hu⟩ := (nzIdem_iff p).mp h
  rw [hu]
  exact ⟨Word.depth u, (iDepth_pair_iff u _).mpr rfl, fun m hm => (iDepth_pair_iff u m).mp hm⟩

/-- **D4**: distinct depths imply distinct nonzero idempotents. -/
theorem ne_of_iDepth_ne {p q : PrefixPartial b} {n m : TreeN} (hp : IDepth p n) (hq : IDepth q m)
    (hnm : n ≠ m) : p ≠ q := fun e => by
  obtain ⟨l, hl, hn⟩ := hp
  obtain ⟨l', hl', hm⟩ := hq
  rw [e] at hl
  exact hnm (by rw [← hn, ← hm, coverPath_unique hl hl'])

theorem PIso.coverPath_map {b' : TreeN} (φ : PIso b b') {p : PrefixPartial b}
    {l : List (PrefixPartial b)} (h : CoverPath p l) : CoverPath (φ.fwd p) (mapL φ.fwd l) := by
  induction h with
  | root => rw [φ.fwd_one]; exact CoverPath.root
  | step _ hc ih => exact CoverPath.step ih ((φ.covers_iff _ _).mpr hc)

/-- The algebraic depth is invariant under isomorphisms. -/
theorem PIso.iDepth_iff {b' : TreeN} (φ : PIso b b') (p : PrefixPartial b) (n : TreeN) :
    IDepth (φ.fwd p) n ↔ IDepth p n := by
  constructor
  · intro ⟨l, hl, hn⟩
    have h := φ.symm.coverPath_map hl
    rw [show φ.symm.fwd (φ.fwd p) = p from φ.bf p] at h
    exact ⟨_, h, by rw [WordAlg.depth_mapL]; exact hn⟩
  · intro ⟨l, hl, hn⟩
    exact ⟨_, φ.coverPath_map hl, by rw [WordAlg.depth_mapL]; exact hn⟩

/-! ## A. Common ancestors -/

/-- `g` is a least common upper bound of `p` and `q` among the nonzero idempotents (order only). -/
def IsLCUB (p q g : PrefixPartial b) : Prop :=
  NZIdem g ∧ ILE p g ∧ ILE q g ∧ ∀ h, NZIdem h → ILE p h → ILE q h → ILE g h

/-- **A1**: `one` is a common nonzero upper bound. -/
theorem common_upper_one (p q : PrefixPartial b) : NZIdem (one : PrefixPartial b) ∧ ILE p one ∧ ILE q one :=
  ⟨nzIdem_one, ile_one p, ile_one q⟩

/-- **A3**: the least common upper bound is the longest common prefix. -/
theorem isLCUB_lcp (u v : Word (Child b)) : IsLCUB (pair u u) (pair v v) (pair (lcp u v) (lcp u v)) := by
  refine ⟨nzIdem_pair _, (ile_pair_iff _ _).mpr (lcp_prefDesc_left u v),
    (ile_pair_iff _ _).mpr (lcp_prefDesc_right u v), fun h hh h1 h2 => ?_⟩
  obtain ⟨w, hw⟩ := (nzIdem_iff h).mp hh
  rw [hw] at h1 h2 ⊢
  exact (ile_pair_iff _ _).mpr ((prefDesc_lcp_iff w u v).mpr
    ⟨(ile_pair_iff _ _).mp h1, (ile_pair_iff _ _).mp h2⟩)

/-- **A2** (uniqueness). -/
theorem isLCUB_unique {p q g g' : PrefixPartial b} (h : IsLCUB p q g) (h' : IsLCUB p q g') : g = g' :=
  ile_antisymm h.1.1 h'.1.1 (h.2.2.2 g' h'.1 h'.2.1 h'.2.2.1) (h'.2.2.2 g h.1 h.2.1 h.2.2.1)

/-- **A2** (existence and uniqueness). -/
theorem isLCUB_exists_unique {p q : PrefixPartial b} (hp : NZIdem p) (hq : NZIdem q) :
    ∃ g, IsLCUB p q g ∧ ∀ g', IsLCUB p q g' → g' = g := by
  obtain ⟨u, hu⟩ := (nzIdem_iff p).mp hp
  obtain ⟨v, hv⟩ := (nzIdem_iff q).mp hq
  rw [hu, hv]
  exact ⟨_, isLCUB_lcp u v, fun g' h' => isLCUB_unique h' (isLCUB_lcp u v)⟩

/-- **A5**: invariance under isomorphisms. -/
theorem PIso.isLCUB_iff {b' : TreeN} (φ : PIso b b') (p q g : PrefixPartial b) :
    IsLCUB (φ.fwd p) (φ.fwd q) (φ.fwd g) ↔ IsLCUB p q g := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨(φ.fwd_nzIdem_iff g).mp h1, (φ.ile_iff p g).mp h2, (φ.ile_iff q g).mp h3,
      fun h hh a1 a2 => (φ.ile_iff g h).mp
        (h4 (φ.fwd h) (φ.fwd_nzIdem hh) ((φ.ile_iff p h).mpr a1) ((φ.ile_iff q h).mpr a2))⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨φ.fwd_nzIdem h1, (φ.ile_iff p g).mpr h2, (φ.ile_iff q g).mpr h3, fun h hh a1 a2 => ?_⟩
    rw [← φ.fb h] at hh a1 a2 ⊢
    exact (φ.ile_iff g _).mpr (h4 _ ((φ.fwd_nzIdem_iff _).mp hh) ((φ.ile_iff p _).mp a1)
      ((φ.ile_iff q _).mp a2))

/-- **A6/A7 (exact form)**: for nonzero idempotents, the product is nonzero iff they are
comparable. -/
theorem mul_ne_zero_iff_comparable {p q : PrefixPartial b} (hp : NZIdem p) (hq : NZIdem q) :
    mulP p q ≠ zero ↔ ILE p q ∨ ILE q p := by
  obtain ⟨u, hu⟩ := (nzIdem_iff p).mp hp
  obtain ⟨v, hv⟩ := (nzIdem_iff q).mp hq
  rw [hu, hv]
  constructor
  · intro h
    rw [mulP_pair] at h
    cases hc : pcmp u v with
    | ext z => exact Or.inr ((ile_pair_iff v u).mpr ⟨z, pcmp_ext_spec u v z hc⟩)
    | ret z => exact Or.inl ((ile_pair_iff u v).mpr ⟨z, pcmp_ret_spec u v z hc⟩)
    | incomp => rw [hc] at h; exact absurd rfl h
  · intro h
    cases h with
    | inl h => unfold ILE at h; rw [h]; exact pair_ne_zero u u
    | inr h =>
      rw [idem_pair_comm]
      unfold ILE at h
      rw [h]
      exact pair_ne_zero v v

/-- **A6**. -/
theorem comparable_mul_ne_zero {p q : PrefixPartial b} (hp : NZIdem p) (hq : NZIdem q)
    (h : ILE p q ∨ ILE q p) : mulP p q ≠ zero :=
  (mul_ne_zero_iff_comparable hp hq).mpr h

/-- **A7**. -/
theorem incomparable_mul_zero {p q : PrefixPartial b} (hp : NZIdem p) (hq : NZIdem q)
    (h1 : ¬ ILE p q) (h2 : ¬ ILE q p) : mulP p q = zero := by
  cases hm : mulP p q with
  | zero => rfl
  | pair x y =>
    exfalso
    cases (mul_ne_zero_iff_comparable hp hq).mp (by rw [hm]; exact pair_ne_zero x y) with
    | inl h => exact h1 h
    | inr h => exact h2 h

/-! ## T. First reconstruction theorem (idempotent tree ≅ prefix-oriented word tree) -/

/-- Covers on `EStar b`. -/
def ECovers (e f : EStar b) : Prop := ICovers e.val f.val

/-- **T1** (vertex bijection). -/
theorem recon_vertex_bij : (∀ u : Word (Child b), eWord (wordE u) = u) ∧
    (∀ e : EStar b, wordE (eWord e) = e) := ⟨eWord_wordE, wordE_eWord⟩

/-- **T2** (root). -/
theorem recon_root : (wordE [] : EStar b).val = one ∧ ∀ e : EStar b, e.val = one → eWord e = [] :=
  ⟨rfl, fun e h => by
    have h' := (eWord_spec e).symm.trans h
    exact (pair_inj h').1⟩

/-- **T3/T4** (edges preserved and reflected). -/
theorem recon_edges (e f : EStar b) : ECovers e f ↔ PrefParent (eWord f) (eWord e) := by
  unfold ECovers
  rw [eWord_spec e, eWord_spec f]
  exact covers_pair_iff _ _

theorem recon_edges_words (u v : Word (Child b)) : ECovers (wordE u) (wordE v) ↔ PrefParent v u :=
  covers_pair_iff u v

/-- **T5** (depth). -/
theorem recon_depth (e : EStar b) (n : TreeN) : IDepth e.val n ↔ n = Word.depth (eWord e) := by
  rw [eWord_spec e]
  exact iDepth_pair_iff _ n

/-- **T6** (ancestry). -/
theorem recon_ancestry (e f : EStar b) : ELE e f ↔ PrefDesc (eWord f) (eWord e) := by
  unfold ELE
  rw [eWord_spec e, eWord_spec f]
  exact ile_pair_iff _ _

/-- **T7** (branching): the children of each vertex are in bijection with `Child b`. -/
theorem recon_branching (f : EStar b) :
    (∀ c : Child b, ECovers (wordE (appL (eWord f) [c])) f) ∧
    (∀ e : EStar b, ECovers e f → ∃ c, e = wordE (appL (eWord f) [c])) ∧
    (∀ c d : Child b, wordE (appL (eWord f) [c]) = wordE (appL (eWord f) [d]) → c = d) := by
  refine ⟨fun c => (recon_edges _ f).mpr ⟨c, rfl⟩, fun e h => ?_, fun c d h =>
    (snoc_inj _ _ (wordE_injective h)).2⟩
  obtain ⟨c, hc⟩ := (recon_edges e f).mp h
  exact ⟨c, by rw [← wordE_eWord e, hc]⟩

/-! ## V. The explicit reversal bridge to the original growth tree -/

/-- The orientation bridge: vertex `e` of the idempotent tree ↦ reversed word in the original
growth tree. -/
def eToGrowth (e : EStar b) : Word (Child b) := reverseWord (eWord e)

def growthToE (w : Word (Child b)) : EStar b := wordE (reverseWord w)

theorem growthToE_eToGrowth (e : EStar b) : growthToE (eToGrowth e) = e := by
  unfold growthToE eToGrowth
  rw [reverse_reverse, wordE_eWord]

theorem eToGrowth_growthToE (w : Word (Child b)) : eToGrowth (growthToE w) = w := by
  unfold growthToE eToGrowth
  rw [eWord_wordE, reverse_reverse]

/-- **V5**. -/
theorem eToGrowth_root : eToGrowth (wordE [] : EStar b) = [] := rfl

/-- **V6**: the reversal bridge is an isomorphism of rooted trees from the idempotent cover tree
onto the original growth tree (edges preserved and reflected). -/
theorem eToGrowth_edges (e f : EStar b) : ECovers e f ↔ Word.IsParent (eToGrowth f) (eToGrowth e) := by
  rw [recon_edges]
  exact prefParent_iff_isParent_reverse _ _

theorem eToGrowth_ancestry (e f : EStar b) : ELE e f ↔ Word.IsDesc (eToGrowth f) (eToGrowth e) := by
  rw [recon_ancestry]
  exact prefDesc_iff_isDesc_reverse _ _

theorem eToGrowth_depth (e : EStar b) (n : TreeN) : IDepth e.val n ↔ n = Word.depth (eToGrowth e) := by
  rw [recon_depth]
  unfold eToGrowth
  rw [depth_reverse]

/-! ## The orientation test in algebraic form -/

/-- **Mandatory first test**: for distinct `c, d`, the idempotent predecessor of `pair [c,d] [c,d]`
is `pair [c] [c]`, not `pair [d] [d]`, while the growth parent of `[c, d]` is `[d]`, not `[c]`. -/
theorem orientation_test {c d : Child b} (h : c ≠ d) :
    ICovers (pair [c, d] [c, d]) (pair [c] [c]) ∧ ¬ ICovers (pair [c, d] [c, d]) (pair [d] [d]) ∧
    Word.IsParent [d] [c, d] ∧ ¬ Word.IsParent [c] [c, d] :=
  ⟨(covers_pair_iff _ _).mpr (prefix_parent_two c d),
    fun hc => growth_not_prefix h ((covers_pair_iff _ _).mp hc),
    growth_parent_two c d, prefix_not_growth h⟩

/-- **`b = 1`**: the idempotent cover relation equals the growth parent relation literally. -/
theorem orientation_unary (u v : Word (Child TreeN.one)) :
    ICovers (pair u u) (pair v v) ↔ Word.IsParent v u := by
  rw [covers_pair_iff, orientation_unary_words]

end PrefixPartial

end LocalStar

end
