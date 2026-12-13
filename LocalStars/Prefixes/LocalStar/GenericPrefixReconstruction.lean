module

public import LocalStar.GenericPrefixNormalForm

@[expose] public section

/-!
# Task 29 — intrinsic reconstruction of the word monoid and of the rooted tree

Source dependencies: the generic presentation and its normal forms only.

All notions are defined from the multiplicative structure of `PresentedOn α`:

* `FullDomainOn x :⇔ x⁻¹ x = 1` (the definition of Task 27/28), equivalently (`fullDomain_iff_leftInv`,
  under propositional decidability) "`x` has a left inverse", which uses multiplication and the
  unit only;
* `FDOn α` (the full-domain elements, closed under multiplication; no hypothesis needed),
  `IsIrredOn` (irreducible full-domain elements), the root `oneFDOn`, the parent relation
  `ParentOn p q :⇔ ∃ irreducible g, q = g p` (left multiplication = **head extension**).

Results (`hd : ∀ x y : α, x = y ∨ x ≠ y` is an explicit hypothesis where needed, and
`[DecidableEq α]` only where a function `FDOn α → Word α` is *computed*):

* `wordFD` is an injective monoid homomorphism `Word α → FDOn α` for every alphabet;
* `fullDomain_iff` (hd): the full-domain elements are exactly the `S(u)`;
* `irred_iff` (hd): the irreducible full-domain elements are exactly the generators `S_x`;
* `fd_word_iso` ([DecidableEq α]): `FDOn α ≅ (Word α, appL, [])` as monoids, with explicit inverse;
* `parent_iff` / `fd_tree_iso`: the reconstructed parent relation is `w ⟶ x :: w`, the root is
  `[]`, so the rooted tree is the original word tree.
-/

open ListOps

namespace LocalStar

namespace PresentedOn

open RawTermOn

variable {α : Type}

theorem relOn_mulOn (x y : PresentedOn α) (a c : Word α) :
    relOn (mulOn x y) a c ↔ ∃ m, relOn y a m ∧ relOn x m c := by
  induction x using ind
  induction y using ind
  exact Iff.rfl

theorem relOn_nfOn (u v a c : Word α) : relOn (nfOn u v) a c ↔ ∃ w, a = appL v w ∧ c = appL u w :=
  relEvalOn_nfTermOn u v a c

/-! ## Full-domain elements -/

/-- **Full-domain elements**: `x⁻¹ x = 1`. -/
def FullDomainOn (x : PresentedOn α) : Prop := mulOn (invOn x) x = oneOn

theorem bwdWordQ_fwdWordQ (u : Word α) : mulOn (bwdWordQ u) (fwdWordQ u) = oneOn := by
  have h := bwd_fwd_cancel_appL u []
  rw [appL_nil] at h
  exact h

theorem fullDomain_fwdWordQ (u : Word α) : FullDomainOn (fwdWordQ u) := by
  show mulOn (invOn (fwdWordQ u)) (fwdWordQ u) = oneOn
  rw [invOn_fwdWordQ]; exact bwdWordQ_fwdWordQ u

theorem fullDomain_oneOn : FullDomainOn (oneOn : PresentedOn α) := fullDomain_fwdWordQ []

theorem fullDomain_fwdOn (x : α) : FullDomainOn (fwdOn x) := by
  rw [← fwdWordQ_single]; exact fullDomain_fwdWordQ [x]

/-- Full-domain elements are closed under multiplication (no hypothesis on `α`). -/
theorem fullDomain_mulOn {x y : PresentedOn α} (hx : FullDomainOn x) (hy : FullDomainOn y) :
    FullDomainOn (mulOn x y) := by
  show mulOn (invOn (mulOn x y)) (mulOn x y) = oneOn
  rw [invOn_mulOn, mulOn_assoc, ← mulOn_assoc (invOn x), hx, oneOn_mulOn]
  exact hy

/-- An element with a left inverse is total at the root in the relational model. -/
theorem total_of_leftInv {x y : PresentedOn α} (h : mulOn y x = oneOn) : ∃ m, relOn x [] m := by
  have h1 : relOn (mulOn y x) [] [] := by rw [h]; exact (rfl : ([] : Word α) = [])
  obtain ⟨m, hm, _⟩ := (relOn_mulOn y x [] []).mp h1
  exact ⟨m, hm⟩

theorem nf_leftInv_eq {u v : Word α} {y : PresentedOn α} (h : mulOn y (nfOn u v) = oneOn) :
    v = [] := by
  obtain ⟨m, hm⟩ := total_of_leftInv h
  obtain ⟨w, hw, _⟩ := (relOn_nfOn u v [] m).mp hm
  exact (WordAlg.appL_eq_nil_both hw.symm).1

/-- **Full-domain characterization** (propositional decidability): the elements with a left
inverse are exactly the forward words `S(u)`. -/
theorem leftInv_iff (hd : ∀ x y : α, x = y ∨ x ≠ y) (x : PresentedOn α) :
    (∃ y, mulOn y x = oneOn) ↔ ∃ u, x = fwdWordQ u := by
  constructor
  · intro ⟨y, hy⟩
    rcases nf_exists_of_dec hd x with hx | ⟨u, v, hx⟩
    · rw [hx, mulOn_zeroOn] at hy
      exact absurd hy zeroOn_ne_oneOn
    · rw [hx] at hy
      have hv := nf_leftInv_eq hy
      rw [hx, hv, ← fwdWordQ_eq_nfOn]
      exact ⟨u, rfl⟩
  · intro ⟨u, hu⟩
    rw [hu]; exact ⟨_, bwdWordQ_fwdWordQ u⟩

theorem fullDomain_iff (hd : ∀ x y : α, x = y ∨ x ≠ y) (x : PresentedOn α) :
    FullDomainOn x ↔ ∃ u, x = fwdWordQ u :=
  ⟨fun h => (leftInv_iff hd x).mp ⟨_, h⟩, fun ⟨u, hu⟩ => hu ▸ fullDomain_fwdWordQ u⟩

/-- `FullDomainOn` is the purely multiplicative property "has a left inverse". -/
theorem fullDomain_iff_leftInv (hd : ∀ x y : α, x = y ∨ x ≠ y) (x : PresentedOn α) :
    FullDomainOn x ↔ ∃ y, mulOn y x = oneOn :=
  ⟨fun h => ⟨_, h⟩, fun h => (fullDomain_iff hd x).mpr ((leftInv_iff hd x).mp h)⟩

/-! ## The full-domain monoid -/

/-- The full-domain elements. -/
def FDOn (α : Type) : Type := { x : PresentedOn α // FullDomainOn x }

def oneFDOn : FDOn α := ⟨oneOn, fullDomain_oneOn⟩

def mulFDOn (x y : FDOn α) : FDOn α := ⟨mulOn x.val y.val, fullDomain_mulOn x.property y.property⟩

theorem fdOn_ext {x y : FDOn α} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The full-domain monoid. -/
def fdMonoidOn (α : Type) : WordAlg.MonoidData (FDOn α) :=
  ⟨mulFDOn, oneFDOn, fun _ _ _ => fdOn_ext (mulOn_assoc _ _ _), fun _ => fdOn_ext (oneOn_mulOn _),
    fun _ => fdOn_ext (mulOn_oneOn _)⟩

/-- Words as full-domain elements. -/
def wordFD (u : Word α) : FDOn α := ⟨fwdWordQ u, fullDomain_fwdWordQ u⟩

theorem wordFD_nil : wordFD ([] : Word α) = oneFDOn := rfl

theorem wordFD_appL (u v : Word α) : wordFD (appL u v) = mulFDOn (wordFD u) (wordFD v) :=
  fdOn_ext (fwdWordQ_appL u v)

/-- `wordFD` is a monoid homomorphism (every alphabet). -/
theorem wordFD_isHom : WordAlg.IsHom (WordAlg.wordMonoid α) (fdMonoidOn α) wordFD :=
  ⟨rfl, wordFD_appL⟩

/-- `wordFD` is injective (every alphabet). -/
theorem wordFD_injective {u v : Word α} (h : wordFD u = wordFD v) : u = v :=
  fwdWordQ_injective (congrArg Subtype.val h)

/-- `wordFD` is surjective (propositional decidability). -/
theorem wordFD_surjective (hd : ∀ x y : α, x = y ∨ x ≠ y) (x : FDOn α) : ∃ u, wordFD u = x := by
  obtain ⟨u, hu⟩ := (fullDomain_iff hd x.val).mp x.property
  exact ⟨u, fdOn_ext hu.symm⟩

section Computable

variable [DecidableEq α]

/-- The forward word of normal-form data (`[]` on zero). -/
def nfFwdPart : NormalFormOn α → Word α
  | NormalFormOn.zero => []
  | NormalFormOn.pair u _ => u

/-- The forward part of an element (computed by the normalizer; `[]` on zero). -/
def fwdPartOn : PresentedOn α → Word α :=
  Quotient.lift (fun t => nfFwdPart (normalizeOn t))
    (fun _ _ h => congrArg nfFwdPart (normalizeOn_sound h))

theorem fwdPartOn_nfOn (u v : Word α) : fwdPartOn (nfOn u v) = u := by
  have h : normalizeOn (nfTermOn u v) = NormalFormOn.pair u v :=
    nfToQ_injective ((normalizeOn_correct (nfTermOn u v)).symm)
  show nfFwdPart (normalizeOn (nfTermOn u v)) = u
  rw [h]
  rfl

theorem fwdPartOn_fwdWordQ (u : Word α) : fwdPartOn (fwdWordQ u) = u := by
  rw [fwdWordQ_eq_nfOn]; exact fwdPartOn_nfOn u []

/-- The computed inverse `FDOn α → Word α`. -/
def fdWord (x : FDOn α) : Word α := fwdPartOn x.val

theorem fdWord_wordFD (u : Word α) : fdWord (wordFD u) = u := fwdPartOn_fwdWordQ u

theorem wordFD_fdWord (x : FDOn α) : wordFD (fdWord x) = x := by
  obtain ⟨u, hu⟩ := wordFD_surjective (fun a b => if h : a = b then Or.inl h else Or.inr h) x
  rw [← hu, fdWord_wordFD]

/-- **M9: the full-domain monoid is the word monoid** `(Word α, appL, [])`, with explicit inverse
maps (explicit `DecidableEq α`). -/
theorem fd_word_iso :
    (∀ u : Word α, fdWord (wordFD u) = u) ∧ (∀ x : FDOn α, wordFD (fdWord x) = x) ∧
    wordFD ([] : Word α) = oneFDOn ∧
    (∀ u v : Word α, wordFD (appL u v) = mulFDOn (wordFD u) (wordFD v)) :=
  ⟨fdWord_wordFD, wordFD_fdWord, rfl, wordFD_appL⟩

theorem fdWord_mul (x y : FDOn α) : fdWord (mulFDOn x y) = appL (fdWord x) (fdWord y) := by
  rw [← wordFD_fdWord x, ← wordFD_fdWord y, ← wordFD_appL, fdWord_wordFD, fdWord_wordFD,
    fdWord_wordFD]

end Computable

/-! ## Irreducible full-domain elements -/

/-- **Irreducible full-domain elements**. -/
def IsIrredOn (g : PresentedOn α) : Prop :=
  FullDomainOn g ∧ g ≠ oneOn ∧
    ∀ p q, FullDomainOn p → FullDomainOn q → g = mulOn p q → p = oneOn ∨ q = oneOn

theorem split_single_on {c : α} : {u w : Word α} → [c] = appL u w → u = [] ∨ w = []
  | [], _, _ => Or.inl rfl
  | _ :: u, w, h => by
    injection h with _ h2
    exact Or.inr (WordAlg.appL_eq_nil_both h2.symm).2

theorem fwdOn_ne_oneOn (x : α) : fwdOn x ≠ oneOn := fun h => by
  rw [← fwdWordQ_single, ← fwdWordQ_nil] at h
  exact nomatch fwdWordQ_injective h

/-- **Irreducible characterization** (propositional decidability): the irreducible full-domain
elements are exactly the generators `S_x`. -/
theorem irred_iff (hd : ∀ x y : α, x = y ∨ x ≠ y) (g : PresentedOn α) :
    IsIrredOn g ↔ ∃ x, g = fwdOn x := by
  constructor
  · intro ⟨hg, h1, h⟩
    obtain ⟨u, hu⟩ := (fullDomain_iff hd g).mp hg
    cases u with
    | nil => exact absurd hu h1
    | cons a u =>
      rcases h (fwdOn a) (fwdWordQ u) (fullDomain_fwdOn a) (fullDomain_fwdWordQ u) hu with e | e
      · exact absurd e (fwdOn_ne_oneOn a)
      · rw [← fwdWordQ_nil] at e
        have e2 := fwdWordQ_injective e
        rw [hu, e2]
        exact ⟨a, fwdWordQ_single a⟩
  · intro ⟨x, hx⟩
    rw [hx]
    refine ⟨fullDomain_fwdOn x, fwdOn_ne_oneOn x, fun p q hp hq he => ?_⟩
    obtain ⟨u, hu⟩ := (fullDomain_iff hd p).mp hp
    obtain ⟨w, hw⟩ := (fullDomain_iff hd q).mp hq
    rw [hu, hw, ← fwdWordQ_appL, ← fwdWordQ_single] at he
    rcases split_single_on (fwdWordQ_injective he) with e | e
    · exact Or.inl (by rw [hu, e]; rfl)
    · exact Or.inr (by rw [hw, e]; rfl)

/-! ## The reconstructed rooted tree -/

/-- **The reconstructed parent relation**: `q` is a child of `p` iff `q = g p` for an irreducible
full-domain `g` (left multiplication). -/
def ParentOn (p q : PresentedOn α) : Prop := ∃ g, IsIrredOn g ∧ q = mulOn g p

/-- **M10**: on forward words the reconstructed parent relation is the head extension
`w ⟶ x :: w` of the original word tree (propositional decidability). -/
theorem parent_iff (hd : ∀ x y : α, x = y ∨ x ≠ y) (w w' : Word α) :
    ParentOn (fwdWordQ w) (fwdWordQ w') ↔ Word.IsParent w w' := by
  constructor
  · intro ⟨g, hg, he⟩
    obtain ⟨x, hx⟩ := (irred_iff hd g).mp hg
    rw [hx] at he
    exact ⟨x, fwdWordQ_injective he⟩
  · intro ⟨x, hx⟩
    exact ⟨fwdOn x, (irred_iff hd _).mpr ⟨x, rfl⟩, by rw [hx]; rfl⟩

/-- The parent relation on the full-domain monoid. -/
def ParentFDOn (p q : FDOn α) : Prop := ParentOn p.val q.val

/-- **M10: the reconstructed rooted tree is the original word tree** `(Word α, [], w ⟶ x :: w)`
(explicit `DecidableEq α`). -/
theorem fd_tree_iso [DecidableEq α] :
    (∀ u : Word α, fdWord (wordFD u) = u) ∧ (∀ x : FDOn α, wordFD (fdWord x) = x) ∧
    (wordFD ([] : Word α)).val = oneOn ∧
    (∀ u v : Word α, Word.IsParent u v ↔ ParentFDOn (wordFD u) (wordFD v)) :=
  ⟨fdWord_wordFD, wordFD_fdWord, rfl,
    fun u v => (parent_iff (fun a b => if h : a = b then Or.inl h else Or.inr h) u v).symm⟩

/-- Right multiplication by a generator is **tail** extension, not the tree's parent relation. -/
theorem right_mul_tail (w : Word α) (x : α) : mulOn (fwdWordQ w) (fwdOn x) = fwdWordQ (appL w [x]) := by
  rw [fwdWordQ_appL, fwdWordQ_single]

end PresentedOn

end LocalStar

end
