module

public import LocalStar.PrefixMorphisms

@[expose] public section

/-!
# Task 27 — Route B: full-domain elements, irreducible generators and the original tree

Source dependencies: `LocalStar.PrefixMorphisms` (hence only `LocalStar.ScalarFreePrefix` and the
primitive word infrastructure).

* `FullDomain p :↔ mulP (invP p) p = one` (F1–F7): exactly the `pair u []`; a submonoid
  isomorphic to the word monoid `(Word (Child b), appL, [])` via `u ↦ pair u []`.
* `IsIrred g`: full domain, `g ≠ one`, and every factorization into full-domain factors has a
  factor `one` — defined from the multiplication only (G1–G6): exactly the `pair [c] []`.
* `ParentFD p q :↔ FullDomain p ∧ ∃ g, IsIrred g ∧ q = mulP g p` (B1–B9): it is **literally** the
  original growth relation `Word.IsParent u v` under `u ↦ pair u []` (`parentFD_pair_iff`) — the
  head-extension orientation `w ⟶ c :: w` is reproduced directly, with no reversal.
* The range map `g ↦ mulP g (invP g)` from irreducibles onto the maximal proper idempotents
  (H1–H5).
-/

open TreeN ListOps

namespace LocalStar

/-! ## Counted ancestry in the original word tree -/

namespace PrefixWord

variable {α : Type}

/-- Counted ancestry in the original growth tree: `n` growth steps from `u` to `v` iff
`v = appL l u` with `depth l = n`. -/
theorem anc_isParent_iff (u v : Word α) (n : TreeN) :
    RootedRel.Anc Word.IsParent u v n ↔ ∃ l, v = appL l u ∧ Word.depth l = n := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl, rfl⟩
    | step _ hp ih =>
      obtain ⟨l, hl, hn⟩ := ih
      obtain ⟨c, hc⟩ := hp
      exact ⟨c :: l, by rw [hc, hl]; rfl, by rw [← hn]; rfl⟩
  · intro ⟨l, hl, hn⟩
    rw [hl, ← hn]
    clear hl hn
    induction l with
    | nil => exact RootedRel.Anc.refl u
    | cons c l ih => exact RootedRel.Anc.step ih ⟨c, rfl⟩

/-- Ancestry in the original growth tree is `Word.IsDesc`. -/
theorem isAnc_isParent_iff (u v : Word α) : RootedRel.IsAnc Word.IsParent u v ↔ Word.IsDesc u v := by
  constructor
  · intro ⟨n, h⟩
    obtain ⟨l, hl, _⟩ := (anc_isParent_iff u v n).mp h
    exact ⟨l, hl⟩
  · intro ⟨l, hl⟩
    exact ⟨Word.depth l, (anc_isParent_iff u v _).mpr ⟨l, hl, rfl⟩⟩

end PrefixWord

namespace PrefixPartial

variable {b : TreeN}

/-! ## F. Full-domain elements -/

/-- `p` has full domain: its partial action is defined on every word. -/
def FullDomain (p : PrefixPartial b) : Prop := mulP (invP p) p = one

/-- **F1**: the full-domain elements are exactly the `pair u []`. -/
theorem fullDomain_iff (p : PrefixPartial b) : FullDomain p ↔ ∃ u, p = pair u [] := by
  constructor
  · intro h
    cases p with
    | zero => exact nomatch h
    | pair u v =>
      have h' : pair v v = pair [] [] := (invP_mulP_pair u v).symm.trans h
      exact ⟨u, by rw [(pair_inj h').1]⟩
  · intro ⟨u, hu⟩
    rw [hu]
    exact invP_mulP_pair u []

theorem fullDomain_pair (u : Word (Child b)) : FullDomain (pair u []) := invP_mulP_pair u []

/-- **F2**. -/
theorem fullDomain_one : FullDomain (one : PrefixPartial b) := fullDomain_pair []

/-- **F3** (closure under multiplication, from the inverse-monoid laws). -/
theorem fullDomain_mul {p q : PrefixPartial b} (hp : FullDomain p) (hq : FullDomain q) :
    FullDomain (mulP p q) := by
  unfold FullDomain at hp hq ⊢
  rw [invP_mulP, mulP_assoc, ← mulP_assoc (invP p), hp, one_mulP, hq]

/-- **F4**. -/
theorem not_fullDomain_zero : ¬ FullDomain (zero : PrefixPartial b) := fun h => nomatch h

/-- **F5**: unique word representation. -/
theorem fullDomain_unique_word {p : PrefixPartial b} (h : FullDomain p) :
    ∃ u, p = pair u [] ∧ ∀ u', p = pair u' [] → u' = u := by
  obtain ⟨u, hu⟩ := (fullDomain_iff p).mp h
  exact ⟨u, hu, fun u' hu' => (pair_inj (hu'.symm.trans hu)).1⟩

/-- **F6**. -/
theorem fd_mul (u v : Word (Child b)) : mulP (pair u []) (pair v []) = pair (appL u v) [] := fwd_mul u v

/-- The full-domain submonoid as a carrier. -/
structure FDStar (b : TreeN) where
  val : PrefixPartial b
  fd : FullDomain val

theorem FDStar.ext {x y : FDStar b} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The left word of an element (`[]` for `zero`). -/
def leftWord : PrefixPartial b → Word (Child b)
  | zero => []
  | pair u _ => u

def wordFD (u : Word (Child b)) : FDStar b := ⟨pair u [], fullDomain_pair u⟩

def fdWord (x : FDStar b) : Word (Child b) := leftWord x.val

def oneFD : FDStar b := wordFD []

def mulFD (x y : FDStar b) : FDStar b := ⟨mulP x.val y.val, fullDomain_mul x.fd y.fd⟩

theorem fdWord_spec (x : FDStar b) : x.val = pair (fdWord x) [] := by
  obtain ⟨u, hu⟩ := (fullDomain_iff x.val).mp x.fd
  unfold fdWord
  rw [hu]
  rfl

theorem fdWord_wordFD (u : Word (Child b)) : fdWord (wordFD u) = u := rfl

theorem wordFD_fdWord (x : FDStar b) : wordFD (fdWord x) = x := FDStar.ext (fdWord_spec x).symm

/-- **F7**: `u ↦ pair u []` is a monoid isomorphism `(Word (Child b), appL, []) ≅` full-domain
submonoid. -/
theorem wordFD_appL (u v : Word (Child b)) : wordFD (appL u v) = mulFD (wordFD u) (wordFD v) :=
  FDStar.ext (fd_mul u v).symm

theorem wordFD_nil : (wordFD [] : FDStar b) = oneFD := rfl

theorem wordFD_injective {u v : Word (Child b)} (h : wordFD u = wordFD v) : u = v := by
  rw [← fdWord_wordFD u, h, fdWord_wordFD]

theorem fdWord_mul (x y : FDStar b) : fdWord (mulFD x y) = appL (fdWord x) (fdWord y) := by
  have e : (mulFD x y).val = pair (appL (fdWord x) (fdWord y)) [] := by
    show mulP x.val y.val = _
    rw [fdWord_spec x, fdWord_spec y, fd_mul]
  show leftWord (mulFD x y).val = _
  rw [e]
  rfl

/-! ## G. Irreducible generators -/

/-- **Irreducible full-domain nonunit**, defined from the multiplication only. -/
def IsIrred (g : PrefixPartial b) : Prop :=
  FullDomain g ∧ g ≠ one ∧ ∀ p q, FullDomain p → FullDomain q → g = mulP p q → p = one ∨ q = one

theorem split_single {c : Child b} {u v : Word (Child b)} (h : [c] = appL u v) : u = [] ∨ v = [] := by
  cases u with
  | nil => exact Or.inl rfl
  | cons a u =>
    injection h with _ h2
    cases u with
    | nil => exact Or.inr h2.symm
    | cons a' u => exact nomatch h2

/-- **G1**: each `pair [c] []` is irreducible. -/
theorem irred_single (c : Child b) : IsIrred (pair [c] [] : PrefixPartial b) := by
  refine ⟨fullDomain_pair [c], (fun h => nomatch (pair_inj h).1), fun p q hp hq h => ?_⟩
  obtain ⟨u, hu⟩ := (fullDomain_iff p).mp hp
  obtain ⟨v, hv⟩ := (fullDomain_iff q).mp hq
  rw [hu, hv, fd_mul] at h
  cases split_single (pair_inj h).1 with
  | inl e => exact Or.inl (by rw [hu, e]; rfl)
  | inr e => exact Or.inr (by rw [hv, e]; rfl)

/-- **G2**: every irreducible element is some `pair [c] []`. -/
theorem irred_form {g : PrefixPartial b} (h : IsIrred g) : ∃ c, g = pair [c] [] := by
  obtain ⟨hfd, h1, hsplit⟩ := h
  obtain ⟨u, hu⟩ := (fullDomain_iff g).mp hfd
  cases u with
  | nil => exact absurd (by rw [hu]; rfl) h1
  | cons c u =>
    refine ⟨c, ?_⟩
    cases hsplit (pair [c] []) (pair u []) (fullDomain_pair _) (fullDomain_pair _)
      (by rw [hu, fd_mul]; rfl) with
    | inl e => exact nomatch (pair_inj e).1
    | inr e => rw [hu, (pair_inj e).1]

theorem irred_iff (g : PrefixPartial b) : IsIrred g ↔ ∃ c, g = pair [c] [] :=
  ⟨irred_form, fun ⟨c, hc⟩ => by rw [hc]; exact irred_single c⟩

/-- **G3**: distinct children give distinct irreducibles. -/
theorem irred_single_injective {c d : Child b}
    (h : (pair [c] [] : PrefixPartial b) = pair [d] []) : c = d := by
  have h1 := (pair_inj h).1
  injection h1

/-- Products of finite lists of elements. -/
def fdProd : List (PrefixPartial b) → PrefixPartial b
  | [] => one
  | g :: l => mulP g (fdProd l)

/-- All list entries are irreducible. -/
def AllIrred : List (PrefixPartial b) → Prop
  | [] => True
  | g :: l => IsIrred g ∧ AllIrred l

/-- The generator list of a word. -/
def genList (u : Word (Child b)) : List (PrefixPartial b) := mapL (fun c => pair [c] []) u

theorem fdProd_genList : (u : Word (Child b)) → fdProd (genList u) = pair u []
  | [] => rfl
  | c :: u => by
    show mulP (pair [c] []) (fdProd (genList u)) = pair (c :: u) []
    rw [fdProd_genList u, fd_mul]
    rfl

theorem allIrred_genList : (u : Word (Child b)) → AllIrred (genList u)
  | [] => trivial
  | c :: u => ⟨irred_single c, allIrred_genList u⟩

/-- **G4**: every full-domain element is a finite product of irreducibles. -/
theorem fd_factor {p : PrefixPartial b} (h : FullDomain p) : ∃ l, AllIrred l ∧ p = fdProd l := by
  obtain ⟨u, hu⟩ := (fullDomain_iff p).mp h
  exact ⟨genList u, allIrred_genList u, by rw [fdProd_genList, hu]⟩

theorem fdProd_allIrred : (l : List (PrefixPartial b)) → AllIrred l → l = genList (leftWord (fdProd l))
  | [], _ => rfl
  | g :: l, ⟨hg, hl⟩ => by
    obtain ⟨c, hc⟩ := irred_form hg
    have e := fdProd_allIrred l hl
    have hp : fdProd l = pair (leftWord (fdProd l)) [] := by
      rw [e, fdProd_genList]
      rfl
    show g :: l = genList (leftWord (mulP g (fdProd l)))
    rw [hc, hp, fd_mul]
    show pair [c] [] :: l = pair [c] [] :: genList (leftWord (fdProd l))
    rw [← e]

/-- **G5**: the factorization into irreducibles is unique. -/
theorem fd_factor_unique {l l' : List (PrefixPartial b)} (h : AllIrred l) (h' : AllIrred l')
    (e : fdProd l = fdProd l') : l = l' := by
  rw [fdProd_allIrred l h, fdProd_allIrred l' h', e]

/-- **G6** (with I4/I5): full domain and irreducibility are preserved by isomorphisms. -/
theorem PIso.fullDomain_iff {b' : TreeN} (φ : PIso b b') (p : PrefixPartial b) :
    FullDomain (φ.fwd p) ↔ FullDomain p := by
  unfold FullDomain
  rw [← φ.fwd_invP, ← φ.mul, ← φ.fwd_one]
  exact ⟨φ.fwd_injective, fun h => by rw [h]⟩

theorem PIso.irred_of {b' : TreeN} (φ : PIso b b') {g : PrefixPartial b} (h : IsIrred g) :
    IsIrred (φ.fwd g) := by
  obtain ⟨hfd, h1, hs⟩ := h
  refine ⟨(φ.fullDomain_iff g).mpr hfd, φ.fwd_ne_one h1, fun p q hp hq e => ?_⟩
  rw [← φ.fb p] at hp e
  rw [← φ.fb q] at hq e
  rw [← φ.mul] at e
  cases hs (φ.bwd p) (φ.bwd q) ((φ.fullDomain_iff _).mp hp) ((φ.fullDomain_iff _).mp hq)
    (φ.fwd_injective e) with
  | inl h => exact Or.inl (by rw [← φ.fb p, h, φ.fwd_one])
  | inr h => exact Or.inr (by rw [← φ.fb q, h, φ.fwd_one])

theorem PIso.irred_iff {b' : TreeN} (φ : PIso b b') (g : PrefixPartial b) :
    IsIrred (φ.fwd g) ↔ IsIrred g := by
  constructor
  · intro h
    have h' := φ.symm.irred_of h
    rw [show φ.symm.fwd (φ.fwd g) = g from φ.bf g] at h'
    exact h'
  · exact φ.irred_of

/-- **G6 (submonoid form)**: a monoid isomorphism between full-domain submonoids (mutually inverse
maps, forward multiplicative) preserves irreducibility; preservation of the identity is derived. -/
theorem fdIso_irred {b' : TreeN} (f : FDStar b → FDStar b') (g : FDStar b' → FDStar b)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (hm : ∀ x y, f (mulFD x y) = mulFD (f x) (f y))
    {x : FDStar b} (h : IsIrred x.val) : IsIrred (f x).val := by
  have f_one : f oneFD = oneFD := by
    have e1 : mulFD (f oneFD) oneFD = f oneFD := FDStar.ext (mulP_one _)
    have e2 : mulFD (f oneFD) oneFD = oneFD := by
      rw [← fg oneFD, ← hm]
      exact congrArg f (FDStar.ext (one_mulP _))
    exact e1.symm.trans e2
  have hg : ∀ y z, g (mulFD y z) = mulFD (g y) (g z) := fun y z => by
    rw [← gf (mulFD (g y) (g z)), hm, fg, fg]
  obtain ⟨_, h1, hs⟩ := h
  refine ⟨(f x).fd, fun e => h1 ?_, fun p q hp hq e => ?_⟩
  · have e' : f x = oneFD := FDStar.ext e
    rw [← gf x, e', ← f_one, gf]
    rfl
  · let P : FDStar b' := ⟨p, hp⟩
    let Q : FDStar b' := ⟨q, hq⟩
    have ex : x = mulFD (g P) (g Q) := by
      rw [← hg, ← gf x]
      exact congrArg g (FDStar.ext e)
    cases hs (g P).val (g Q).val (g P).fd (g Q).fd (congrArg FDStar.val ex) with
    | inl h =>
      left
      have e2 : g P = oneFD := FDStar.ext h
      have e3 : P = oneFD := by rw [← fg P, e2, f_one]
      exact congrArg FDStar.val e3
    | inr h =>
      right
      have e2 : g Q = oneFD := FDStar.ext h
      have e3 : Q = oneFD := by rw [← fg Q, e2, f_one]
      exact congrArg FDStar.val e3

/-! ## B. The original tree from multiplication -/

/-- **The algebraic growth relation**: `q` is obtained from the full-domain `p` by left
multiplication with an irreducible. -/
def ParentFD (p q : PrefixPartial b) : Prop := FullDomain p ∧ ∃ g, IsIrred g ∧ q = mulP g p

/-- **B6**: `ParentFD` is literally the original `Word.IsParent` under `u ↦ pair u []`. -/
theorem parentFD_pair_iff (u v : Word (Child b)) :
    ParentFD (pair u [] : PrefixPartial b) (pair v []) ↔ Word.IsParent u v := by
  constructor
  · intro ⟨_, g, hg, hv⟩
    obtain ⟨c, hc⟩ := irred_form hg
    rw [hc, fd_mul] at hv
    exact ⟨c, (pair_inj hv).1⟩
  · intro ⟨c, hc⟩
    exact ⟨fullDomain_pair u, pair [c] [], irred_single c, by rw [fd_mul, hc]; rfl⟩

theorem parentFD_fd_right {p q : PrefixPartial b} (h : ParentFD p q) : FullDomain q := by
  obtain ⟨hp, g, hg, hq⟩ := h
  rw [hq]
  exact fullDomain_mul hg.1 hp

theorem parentFD_cases {p q : PrefixPartial b} (h : ParentFD p q) :
    ∃ u v, p = pair u [] ∧ q = pair v [] ∧ Word.IsParent u v := by
  obtain ⟨u, hu⟩ := (fullDomain_iff p).mp h.1
  obtain ⟨v, hv⟩ := (fullDomain_iff q).mp (parentFD_fd_right h)
  rw [hu, hv] at h
  exact ⟨u, v, hu, hv, (parentFD_pair_iff u v).mp h⟩

/-- **B1** (root): `one` has no parent. -/
theorem one_no_parentFD (p : PrefixPartial b) : ¬ ParentFD p one := fun h => by
  obtain ⟨u, v, _, hv, c, hc⟩ := parentFD_cases h
  have e := (pair_inj hv).1
  rw [hc] at e
  exact nomatch e

/-- **B1/B2**: every full-domain element other than `one` has a parent, and it is unique. -/
theorem exists_parentFD {q : PrefixPartial b} (h : FullDomain q) (h1 : q ≠ one) : ∃ p, ParentFD p q := by
  obtain ⟨v, hv⟩ := (fullDomain_iff q).mp h
  cases v with
  | nil => exact absurd (by rw [hv]; rfl) h1
  | cons c u => exact ⟨pair u [], by rw [hv]; exact (parentFD_pair_iff u (c :: u)).mpr ⟨c, rfl⟩⟩

theorem parentFD_unique {p p' q : PrefixPartial b} (h : ParentFD p q) (h' : ParentFD p' q) : p = p' := by
  obtain ⟨u, v, hu, hv, hp⟩ := parentFD_cases h
  obtain ⟨u', v', hu', hv', hp'⟩ := parentFD_cases h'
  rw [hv] at hv'
  rw [(pair_inj hv').1] at hp
  rw [hu, hu', Word.parent_unique hp hp']

/-- **B1** (uniqueness of the root): a full-domain element without a parent is `one`. -/
theorem root_unique {q : PrefixPartial b} (h : FullDomain q) (hno : ∀ p, ¬ ParentFD p q) : q = one := by
  cases (inferInstance : Decidable (leftWord q = [])) with
  | isTrue e =>
    obtain ⟨v, hv⟩ := (fullDomain_iff q).mp h
    rw [hv] at e ⊢
    rw [show v = [] from e]
    rfl
  | isFalse ne =>
    obtain ⟨p, hp⟩ := exists_parentFD h (fun e => ne (by rw [e]; rfl))
    exact absurd hp (hno p)

/-- **B3**: distinct irreducible generators produce distinct children. -/
theorem distinct_children {g g' p : PrefixPartial b} (hg : IsIrred g) (hg' : IsIrred g')
    (hp : FullDomain p) (h : mulP g p = mulP g' p) : g = g' := by
  obtain ⟨c, hc⟩ := irred_form hg
  obtain ⟨c', hc'⟩ := irred_form hg'
  obtain ⟨u, hu⟩ := (fullDomain_iff p).mp hp
  rw [hc, hc', hu, fd_mul, fd_mul] at h
  have e : c :: u = c' :: u := (pair_inj h).1
  injection e with e1 _
  rw [hc, hc', e1]

/-- Counted ancestry in the full-domain tree. -/
theorem anc_parentFD_iff (u : Word (Child b)) (q : PrefixPartial b) (n : TreeN) :
    RootedRel.Anc ParentFD (pair u []) q n ↔ ∃ l, q = pair (appL l u) [] ∧ Word.depth l = n := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl, rfl⟩
    | step _ hp ih =>
      obtain ⟨l, hl, hn⟩ := ih
      rw [hl] at hp
      obtain ⟨_, g, hg, hz⟩ := hp
      obtain ⟨c, hc⟩ := irred_form hg
      rw [hc, fd_mul] at hz
      exact ⟨c :: l, hz, by rw [← hn]; rfl⟩
  · intro ⟨l, hl, hn⟩
    rw [hl, ← hn]
    clear hl hn
    induction l with
    | nil => exact RootedRel.Anc.refl _
    | cons c l ih =>
      exact RootedRel.Anc.step ih ((parentFD_pair_iff _ _).mpr ⟨c, rfl⟩)

/-- **B4/B8**: every full-domain element is reached from `one` in exactly `Word.depth u` steps. -/
theorem anc_one_iff (u : Word (Child b)) (n : TreeN) :
    RootedRel.Anc ParentFD (one : PrefixPartial b) (pair u []) n ↔ n = Word.depth u := by
  rw [show (one : PrefixPartial b) = pair [] [] from rfl, anc_parentFD_iff]
  constructor
  · intro ⟨l, hl, hn⟩
    rw [← hn, (pair_inj hl).1, appL_nil]
  · intro hn
    exact ⟨u, by rw [appL_nil], hn.symm⟩

theorem reachable_from_one {q : PrefixPartial b} (h : FullDomain q) : ∃ n, RootedRel.Anc ParentFD one q n := by
  obtain ⟨u, hu⟩ := (fullDomain_iff q).mp h
  exact ⟨Word.depth u, by rw [hu]; exact (anc_one_iff u _).mpr rfl⟩

/-- **B5**: there are no directed cycles. -/
theorem no_cycle {p : PrefixPartial b} (hp : FullDomain p) (n : TreeN) :
    ¬ RootedRel.Anc ParentFD p p (succ n) := fun h => by
  obtain ⟨u, hu⟩ := (fullDomain_iff p).mp hp
  rw [hu] at h
  obtain ⟨l, hl, hn⟩ := (anc_parentFD_iff u _ _).mp h
  have e : l = [] := WordAlg.appL_eq_self (pair_inj hl).1.symm
  rw [e] at hn
  exact nomatch hn

/-- **B7**: ancestry agrees with `Word.IsDesc`. -/
theorem isAnc_parentFD_iff (u v : Word (Child b)) :
    RootedRel.IsAnc ParentFD (pair u [] : PrefixPartial b) (pair v []) ↔ Word.IsDesc u v := by
  constructor
  · intro ⟨n, h⟩
    obtain ⟨l, hl, _⟩ := (anc_parentFD_iff u _ n).mp h
    exact ⟨l, (pair_inj hl).1⟩
  · intro ⟨l, hl⟩
    exact ⟨Word.depth l, (anc_parentFD_iff u _ _).mpr ⟨l, by rw [hl], rfl⟩⟩

/-- The growth relation on the carrier `FDStar b`. -/
def ParentFDS (x y : FDStar b) : Prop := ParentFD x.val y.val

/-- **B9**: `u ↦ pair u []` is an isomorphism of rooted trees from the original addressed word
tree onto the full-domain tree (vertex bijection, root, edges in both directions). -/
theorem fdTree_iso :
    (∀ u : Word (Child b), fdWord (wordFD u) = u) ∧ (∀ x : FDStar b, wordFD (fdWord x) = x) ∧
    (wordFD [] : FDStar b).val = one ∧
    (∀ u v : Word (Child b), Word.IsParent u v ↔ ParentFDS (wordFD u) (wordFD v)) :=
  ⟨fdWord_wordFD, wordFD_fdWord, rfl, fun u v => (parentFD_pair_iff u v).symm⟩

theorem fdTree_anc (u v : Word (Child b)) (n : TreeN) :
    RootedRel.Anc Word.IsParent u v n ↔ RootedRel.Anc ParentFDS (wordFD u) (wordFD v) n :=
  RootedRel.anc_transport wordFD fdWord fdWord_wordFD wordFD_fdWord (fun u v => (parentFD_pair_iff u v).symm)
    u v n

/-! ## H. The range map: irreducibles ↦ maximal proper idempotents -/

/-- The range idempotent `g g⁻¹`. -/
def rangeIdem (g : PrefixPartial b) : PrefixPartial b := mulP g (invP g)

theorem rangeIdem_pair (u : Word (Child b)) : rangeIdem (pair u [] : PrefixPartial b) = pair u u :=
  mulP_invP_pair u []

/-- **H1**: on full-domain elements the range map gives nonzero idempotents. -/
theorem rangeIdem_idem {g : PrefixPartial b} (h : FullDomain g) : IsIdem (rangeIdem g) ∧ rangeIdem g ≠ zero := by
  obtain ⟨u, hu⟩ := (fullDomain_iff g).mp h
  rw [hu, rangeIdem_pair]
  exact ⟨idem_pair_self u, pair_ne_zero u u⟩

/-- The range map is injective on full-domain elements. -/
theorem rangeIdem_injective_fd {g g' : PrefixPartial b} (h : FullDomain g) (h' : FullDomain g')
    (e : rangeIdem g = rangeIdem g') : g = g' := by
  obtain ⟨u, hu⟩ := (fullDomain_iff g).mp h
  obtain ⟨u', hu'⟩ := (fullDomain_iff g').mp h'
  rw [hu, hu', rangeIdem_pair, rangeIdem_pair] at e
  rw [hu, hu', (pair_inj e).1]

/-- **H2**. -/
theorem rangeIdem_irred_max {g : PrefixPartial b} (h : IsIrred g) : MaxProperIdem (rangeIdem g) := by
  obtain ⟨c, hc⟩ := irred_form h
  rw [hc, rangeIdem_pair]
  exact (maxProperIdem_iff _).mpr ⟨c, rfl⟩

/-- **H3**. -/
theorem rangeIdem_injective {g g' : PrefixPartial b} (h : IsIrred g) (h' : IsIrred g')
    (e : rangeIdem g = rangeIdem g') : g = g' :=
  rangeIdem_injective_fd h.1 h'.1 e

/-- **H4**. -/
theorem rangeIdem_surjective {e : PrefixPartial b} (h : MaxProperIdem e) :
    ∃ g, IsIrred g ∧ rangeIdem g = e := by
  obtain ⟨c, hc⟩ := (maxProperIdem_iff e).mp h
  exact ⟨pair [c] [], irred_single c, by rw [hc, rangeIdem_pair]⟩

/-- **H5**. -/
theorem PIso.rangeIdem {b' : TreeN} (φ : PIso b b') (g : PrefixPartial b) :
    φ.fwd (rangeIdem g) = rangeIdem (φ.fwd g) := by
  unfold PrefixPartial.rangeIdem
  rw [φ.mul, φ.fwd_invP]

end PrefixPartial

end LocalStar

end
