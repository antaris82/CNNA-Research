module

public import LocalStar.IdempotentTree
public import LocalStar.FullDomainTree

@[expose] public section

/-!
# Task 27 — comparison of the two routes, arity invariance and automorphism classification

Source dependencies: `LocalStar.IdempotentTree` and `LocalStar.FullDomainTree` (hence only the
scalar-free prefix carrier and the primitive word infrastructure).

* **Comparison** (§13): the algebraic literal-index map `rangeE : x ↦ x x⁻¹` (`pair u [] ↦ pair u u`)
  is a bijection from the full-domain tree onto the idempotent tree which does **not** preserve
  edges for `b ≥ 2` (`literal_index_not_edge`), but does for `b = 1` (`literal_index_unary`); the
  edge-preserving conversion is `fdToE` (word reversal), `fdToE_edges`.  Both trees are regular
  with branching set `Child b` (`fd_branching`, `recon_branching`).
* **Arity invariance** (§15): every `PIso b b'` induces mutually inverse child bijections
  (`childMap`, `childMap_symm_left/right`); a small reusable counting lemma
  (`child_inj_le`: an injection `Child b → Child b'` forces `b ≤ b'`) gives `arity_invariant`.
* **Alphabet automorphisms** (§16): `mapPP σ` for injective `σ` preserves `zero`, `one`,
  multiplication and inverse; `permIso` for a bijection.  Labels move (`perm_moves_label`).
* **Classification** (§17): every isomorphism is `mapPP` of its induced child bijection
  (`iso_eq_mapPP`); an isomorphism is determined by its values on the irreducibles.
* Distances / edges / histories: transport of the full-domain and idempotent trees along
  isomorphisms (`PIso.parentFD_iff`, `isoFD`), primitive edge counterparts, history fibers.
-/

open TreeN ListOps

namespace LocalStar

namespace PrefixPartial

open PrefixWord

variable {b : TreeN}

/-! ## §13. Comparison of the two reconstruction routes -/

/-- The algebraic literal-index map from the full-domain tree to the idempotent tree:
`x ↦ x x⁻¹`. -/
def rangeE (x : FDStar b) : EStar b := ⟨rangeIdem x.val, rangeIdem_idem x.fd⟩

theorem rangeE_wordFD (u : Word (Child b)) : rangeE (wordFD u) = wordE u :=
  EStar.ext (rangeIdem_pair u)

/-- The literal-index map is a bijection of carriers. -/
theorem rangeE_bij : (∀ x y : FDStar b, rangeE x = rangeE y → x = y) ∧ (∀ e : EStar b, ∃ x, rangeE x = e) :=
  ⟨fun x y h => FDStar.ext (rangeIdem_injective_fd x.fd y.fd (congrArg EStar.val h)),
    fun e => ⟨wordFD (eWord e), by rw [rangeE_wordFD, wordE_eWord]⟩⟩

/-- **The literal common index does not preserve edges** (two distinct children): `pair [c,d] []`
is a growth child of `pair [d] []`, but `pair [c,d] [c,d]` does not cover `pair [d] [d]`; and
`pair [c,d] [c,d]` covers `pair [c] [c]` although `pair [c,d] []` is not a child of `pair [c] []`. -/
theorem literal_index_not_edge {c d : Child b} (h : c ≠ d) :
    ParentFD (pair [d] [] : PrefixPartial b) (pair [c, d] []) ∧
    ¬ ICovers (pair [c, d] [c, d] : PrefixPartial b) (pair [d] [d]) ∧
    ICovers (pair [c, d] [c, d] : PrefixPartial b) (pair [c] [c]) ∧
    ¬ ParentFD (pair [c] [] : PrefixPartial b) (pair [c, d] []) :=
  ⟨(parentFD_pair_iff _ _).mpr (growth_parent_two c d), (orientation_test h).2.1, (orientation_test h).1,
    fun hp => prefix_not_growth h ((parentFD_pair_iff _ _).mp hp)⟩

/-- **`b = 1`**: the literal-index map preserves and reflects edges. -/
theorem literal_index_unary (x y : FDStar TreeN.one) : ParentFDS x y ↔ ECovers (rangeE y) (rangeE x) := by
  rw [← wordFD_fdWord x, ← wordFD_fdWord y, rangeE_wordFD, rangeE_wordFD]
  show ParentFD (pair (fdWord x) []) (pair (fdWord y) []) ↔
    ICovers (pair (fdWord y) (fdWord y)) (pair (fdWord x) (fdWord x))
  exact (parentFD_pair_iff _ _).trans (orientation_unary _ _).symm

/-- The **edge-preserving conversion** full-domain tree → idempotent tree (word reversal). -/
def fdToE (x : FDStar b) : EStar b := wordE (reverseWord (fdWord x))

def eToFD (e : EStar b) : FDStar b := wordFD (reverseWord (eWord e))

theorem eToFD_fdToE (x : FDStar b) : eToFD (fdToE x) = x := by
  unfold eToFD fdToE
  rw [eWord_wordE, reverse_reverse, wordFD_fdWord]

theorem fdToE_eToFD (e : EStar b) : fdToE (eToFD e) = e := by
  unfold eToFD fdToE
  rw [fdWord_wordFD, reverse_reverse, wordE_eWord]

/-- The conversion maps growth edges to cover edges and back (parent/child roles respected). -/
theorem fdToE_edges (x y : FDStar b) : ParentFDS x y ↔ ECovers (fdToE y) (fdToE x) := by
  unfold ParentFDS fdToE
  rw [fdWord_spec x, fdWord_spec y, parentFD_pair_iff, recon_edges_words,
    isParent_iff_prefParent_reverse]

theorem fdToE_root : fdToE (wordFD [] : FDStar b) = wordE [] := rfl

/-- Regular branching of the full-domain tree: the children of `p` are exactly the
`mulP (pair [c] []) p`, injectively in `c`. -/
theorem fd_branching {p : PrefixPartial b} (hp : FullDomain p) :
    (∀ c : Child b, ParentFD p (mulP (pair [c] []) p)) ∧
    (∀ q, ParentFD p q → ∃ c : Child b, q = mulP (pair [c] []) p) ∧
    (∀ c d : Child b, mulP (pair [c] []) p = mulP (pair [d] []) p → c = d) :=
  ⟨fun c => ⟨hp, pair [c] [], irred_single c, rfl⟩,
    fun q ⟨_, g, hg, hq⟩ => by
      obtain ⟨c, hc⟩ := irred_form hg
      exact ⟨c, by rw [hq, hc]⟩,
    fun c d h => irred_single_injective (distinct_children (irred_single c) (irred_single d) hp h)⟩

/-- **A11**: first-level branching through both methods, connected by the range map. -/
theorem first_level_both (c : Child b) :
    IsIrred (pair [c] [] : PrefixPartial b) ∧ MaxProperIdem (pair [c] [c] : PrefixPartial b) ∧
    rangeIdem (pair [c] [] : PrefixPartial b) = pair [c] [c] ∧
    ParentFD (one : PrefixPartial b) (pair [c] []) ∧ ICovers (pair [c] [c] : PrefixPartial b) one :=
  ⟨irred_single c, (maxProperIdem_iff _).mpr ⟨c, rfl⟩, rangeIdem_pair [c],
    (parentFD_pair_iff [] [c]).mpr ⟨c, rfl⟩, (covers_pair_iff [c] []).mpr ⟨c, rfl⟩⟩

/-! ## §15. Isomorphisms preserve the tree structures; arity invariance -/

theorem PIso.parentFD_iff {b' : TreeN} (φ : PIso b b') (p q : PrefixPartial b) :
    ParentFD (φ.fwd p) (φ.fwd q) ↔ ParentFD p q := by
  constructor
  · intro ⟨hp, g, hg, hq⟩
    rw [← φ.fb g, ← φ.mul] at hq
    rw [← φ.fb g] at hg
    exact ⟨(φ.fullDomain_iff p).mp hp, φ.bwd g, (φ.irred_iff _).mp hg, φ.fwd_injective hq⟩
  · intro ⟨hp, g, hg, hq⟩
    exact ⟨(φ.fullDomain_iff p).mpr hp, φ.fwd g, (φ.irred_iff g).mpr hg, by rw [hq, φ.mul]⟩

/-- The induced map of full-domain trees. -/
def PIso.fdMap {b' : TreeN} (φ : PIso b b') (x : FDStar b) : FDStar b' :=
  ⟨φ.fwd x.val, (φ.fullDomain_iff _).mpr x.fd⟩

theorem PIso.fdMap_symm {b' : TreeN} (φ : PIso b b') (x : FDStar b) : φ.symm.fdMap (φ.fdMap x) = x :=
  FDStar.ext (φ.bf x.val)

theorem PIso.fdMap_symm' {b' : TreeN} (φ : PIso b b') (y : FDStar b') : φ.fdMap (φ.symm.fdMap y) = y :=
  FDStar.ext (φ.fb y.val)

theorem PIso.fdMap_edges {b' : TreeN} (φ : PIso b b') (x y : FDStar b) :
    ParentFDS x y ↔ ParentFDS (φ.fdMap x) (φ.fdMap y) := (φ.parentFD_iff x.val y.val).symm

/-- The induced map of idempotent trees. -/
def PIso.eMap {b' : TreeN} (φ : PIso b b') (e : EStar b) : EStar b' := ⟨φ.fwd e.val, φ.fwd_nzIdem e.nz⟩

theorem PIso.eMap_symm {b' : TreeN} (φ : PIso b b') (e : EStar b) : φ.symm.eMap (φ.eMap e) = e :=
  EStar.ext (φ.bf e.val)

theorem PIso.eMap_symm' {b' : TreeN} (φ : PIso b b') (f : EStar b') : φ.eMap (φ.symm.eMap f) = f :=
  EStar.ext (φ.fb f.val)

theorem PIso.eMap_edges {b' : TreeN} (φ : PIso b b') (e f : EStar b) :
    ECovers e f ↔ ECovers (φ.eMap e) (φ.eMap f) := (φ.covers_iff e.val f.val).symm

theorem irred_nil_absurd {v : Word (Child b)} (h : IsIrred (pair [] v : PrefixPartial b)) : False := by
  obtain ⟨c, hc⟩ := irred_form h
  exact nomatch (pair_inj hc).1

/-- The letter of an irreducible element. -/
def irredLetter : (g : PrefixPartial b) → IsIrred g → Child b
  | zero, h => False.elim (not_fullDomain_zero h.1)
  | pair [] _, h => False.elim (irred_nil_absurd h)
  | pair (c :: _) _, _ => c

theorem irredLetter_spec (g : PrefixPartial b) (h : IsIrred g) : g = pair [irredLetter g h] [] := by
  obtain ⟨c, hc⟩ := irred_form h
  subst hc
  rfl

/-- **I6**: the child map induced by an isomorphism. -/
def childMap {b' : TreeN} (φ : PIso b b') (c : Child b) : Child b' :=
  irredLetter (φ.fwd (pair [c] [])) ((φ.irred_iff _).mpr (irred_single c))

theorem childMap_spec {b' : TreeN} (φ : PIso b b') (c : Child b) :
    φ.fwd (pair [c] []) = pair [childMap φ c] [] :=
  irredLetter_spec _ _

/-- **I9**: the reverse isomorphism induces the inverse map. -/
theorem childMap_symm_left {b' : TreeN} (φ : PIso b b') (c : Child b) :
    childMap φ.symm (childMap φ c) = c := by
  have h := childMap_spec φ.symm (childMap φ c)
  rw [← childMap_spec φ c] at h
  exact irred_single_injective (h.symm.trans (φ.bf _))

theorem childMap_symm_right {b' : TreeN} (φ : PIso b b') (c : Child b') :
    childMap φ (childMap φ.symm c) = c := childMap_symm_left φ.symm c

/-- **I7**. -/
theorem childMap_injective {b' : TreeN} (φ : PIso b b') {c d : Child b}
    (h : childMap φ c = childMap φ d) : c = d := by
  rw [← childMap_symm_left φ c, h, childMap_symm_left]

/-- **I8**. -/
theorem childMap_surjective {b' : TreeN} (φ : PIso b b') (c : Child b') : ∃ d, childMap φ d = c :=
  ⟨childMap φ.symm c, childMap_symm_right φ c⟩

/-! ### A small reusable counting lemma: injections of finite alphabets -/

theorem child_idx_lt_of_ne {c' : UnitChild} {bp' : TreeN} (y : Child (c' :: bp')) (h : y.idx ≠ bp') :
    PathLT y.idx bp' := by
  have h2 : PathLT y.idx (succ bp') := by
    cases c'
    exact y.lt
  cases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h2) with
  | inl e => exact absurd e h
  | inr l => exact l

theorem last_idx_ne {c c' : UnitChild} {bp bp' : TreeN} (f : Child (c :: bp) → Child (c' :: bp'))
    (hf : ∀ x y, f x = f y → x = y) (x : Child bp) (h : (f (Child.incl c x)).idx = bp') :
    (f (Child.last c bp)).idx ≠ bp' := fun e =>
  Child.last_ne_incl c x (hf _ _ (Child.ext (e.trans h.symm)))

/-- Removal of the last letter from an injection `Child (c :: bp) → Child (c' :: bp')`. -/
def shrinkMap {c c' : UnitChild} {bp bp' : TreeN} (f : Child (c :: bp) → Child (c' :: bp'))
    (hf : ∀ x y, f x = f y → x = y) (x : Child bp) : Child bp' :=
  match TreeN.decEq (f (Child.incl c x)).idx bp' with
  | isTrue h => ⟨(f (Child.last c bp)).idx, child_idx_lt_of_ne _ (last_idx_ne f hf x h)⟩
  | isFalse h => ⟨(f (Child.incl c x)).idx, child_idx_lt_of_ne _ h⟩

theorem shrinkMap_cases {c c' : UnitChild} {bp bp' : TreeN} (f : Child (c :: bp) → Child (c' :: bp'))
    (hf : ∀ x y, f x = f y → x = y) (x : Child bp) :
    ((f (Child.incl c x)).idx ≠ bp' ∧ (shrinkMap f hf x).idx = (f (Child.incl c x)).idx) ∨
    ((f (Child.incl c x)).idx = bp' ∧ (shrinkMap f hf x).idx = (f (Child.last c bp)).idx) := by
  unfold shrinkMap
  split
  next h _ => exact Or.inr ⟨h, rfl⟩
  next h _ => exact Or.inl ⟨h, rfl⟩

theorem shrinkMap_injective {c c' : UnitChild} {bp bp' : TreeN} (f : Child (c :: bp) → Child (c' :: bp'))
    (hf : ∀ x y, f x = f y → x = y) (x y : Child bp) (h : shrinkMap f hf x = shrinkMap f hf y) : x = y := by
  have hi : (shrinkMap f hf x).idx = (shrinkMap f hf y).idx := by rw [h]
  have back : ∀ {s t : Child (c :: bp)}, (f s).idx = (f t).idx → s = t := fun e => hf _ _ (Child.ext e)
  cases shrinkMap_cases f hf x with
  | inl hx =>
    cases shrinkMap_cases f hf y with
    | inl hy =>
      rw [hx.2, hy.2] at hi
      exact Child.incl_injective (back hi)
    | inr hy =>
      rw [hx.2, hy.2] at hi
      exact absurd (back hi).symm (Child.last_ne_incl c x)
  | inr hx =>
    cases shrinkMap_cases f hf y with
    | inl hy =>
      rw [hx.2, hy.2] at hi
      exact absurd (back hi) (Child.last_ne_incl c y)
    | inr hy => exact Child.incl_injective (back (hx.1.trans hy.1.symm))

/-- **Counting lemma**: an injection `Child b → Child b'` forces `b ≤ b'` (in `TreeN`). -/
theorem child_inj_le : (b b' : TreeN) → (f : Child b → Child b') → (∀ x y, f x = f y → x = y) →
    PathLE b b'
  | [], b', _, _ => PathLE.zero_le b'
  | c :: bp, [], f, _ => False.elim (Child.zero_empty (f (Child.last c bp)))
  | c :: bp, c' :: bp', f, hf =>
    PathLE.succ_le c c' (child_inj_le bp bp' (shrinkMap f hf) (shrinkMap_injective f hf))

/-- **Mutually inverse child maps force equal arities.** -/
theorem child_bij_eq {b' : TreeN} (f : Child b → Child b') (g : Child b' → Child b)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : b = b' :=
  TreeN.le_antisymm
    (child_inj_le b b' f fun x y h => by rw [← gf x, h, gf])
    (child_inj_le b' b g fun x y h => by rw [← fg x, h, fg])

/-- **Arity invariance**: `PrefixPartial b ≅ PrefixPartial b'` implies `b = b'`. -/
theorem arity_invariant {b' : TreeN} (φ : PIso b b') : b = b' :=
  child_bij_eq (childMap φ) (childMap φ.symm) (childMap_symm_left φ) (childMap_symm_right φ)

/-! ## §16. Alphabet-induced isomorphisms -/

variable {b' : TreeN}

/-- Comparison outcomes transported along a letter map. -/
def mapCmp (σ : Child b → Child b') : PCmp b → PCmp b'
  | PCmp.ext z => PCmp.ext (mapL σ z)
  | PCmp.ret z => PCmp.ret (mapL σ z)
  | PCmp.incomp => PCmp.incomp

theorem pcmp_mapL (σ : Child b → Child b') (hσ : ∀ x y, σ x = σ y → x = y) :
    (v x : Word (Child b)) → pcmp (mapL σ v) (mapL σ x) = mapCmp σ (pcmp v x)
  | [], x => rfl
  | a :: v, [] => rfl
  | a :: v, c :: x => by
    show (if σ a = σ c then pcmp (mapL σ v) (mapL σ x) else PCmp.incomp) =
      mapCmp σ (if a = c then pcmp v x else PCmp.incomp)
    cases Child.decEq a c with
    | isTrue h => rw [ite_eq_left h, ite_eq_left (congrArg σ h), pcmp_mapL σ hσ v x]
    | isFalse h =>
      rw [ite_eq_right h, ite_eq_right (fun e => h (hσ _ _ e))]
      rfl

/-- **The map induced by a letter map**: `pair u v ↦ pair (map σ u) (map σ v)`. -/
def mapPP (σ : Child b → Child b') : PrefixPartial b → PrefixPartial b'
  | zero => zero
  | pair u v => pair (mapL σ u) (mapL σ v)

/-- **U1**. -/
theorem mapPP_zero (σ : Child b → Child b') : mapPP σ zero = zero := rfl

/-- **U2**. -/
theorem mapPP_one (σ : Child b → Child b') : mapPP σ one = one := rfl

/-- **U3**: multiplication is preserved (for injective `σ`). -/
theorem mapPP_mul (σ : Child b → Child b') (hσ : ∀ x y, σ x = σ y → x = y) (p q : PrefixPartial b) :
    mapPP σ (mulP p q) = mulP (mapPP σ p) (mapPP σ q) := by
  cases p with
  | zero => rfl
  | pair u v =>
    cases q with
    | zero => rfl
    | pair x y =>
      show mapPP σ (mulCmp u y (pcmp v x)) = mulCmp (mapL σ u) (mapL σ y) (pcmp (mapL σ v) (mapL σ x))
      rw [pcmp_mapL σ hσ]
      cases pcmp v x with
      | ext z =>
        show pair (mapL σ (appL u z)) (mapL σ y) = pair (appL (mapL σ u) (mapL σ z)) (mapL σ y)
        rw [mapL_appL]
      | ret z =>
        show pair (mapL σ u) (mapL σ (appL y z)) = pair (mapL σ u) (appL (mapL σ y) (mapL σ z))
        rw [mapL_appL]
      | incomp => rfl

/-- **U4**. -/
theorem mapPP_invP (σ : Child b → Child b') (p : PrefixPartial b) : mapPP σ (invP p) = invP (mapPP σ p) := by
  cases p <;> rfl

theorem mapL_comp {α β γ : Type} (f : α → β) (g : β → γ) : (w : List α) → mapL g (mapL f w) = mapL (fun a => g (f a)) w :=
  WordAlg.mapL_comp_word f g

theorem mapL_id_of {α : Type} (f : α → α) (hf : ∀ a, f a = a) : (w : List α) → mapL f w = w
  | [] => rfl
  | a :: w => by
    show f a :: mapL f w = a :: w
    rw [hf a, mapL_id_of f hf w]

theorem mapPP_comp_id (σ : Child b → Child b') (τ : Child b' → Child b) (h : ∀ i, τ (σ i) = i)
    (p : PrefixPartial b) : mapPP τ (mapPP σ p) = p := by
  cases p with
  | zero => rfl
  | pair u v =>
    show pair (mapL τ (mapL σ u)) (mapL τ (mapL σ v)) = pair u v
    rw [mapL_comp, mapL_comp, mapL_id_of _ h, mapL_id_of _ h]

/-- **U5**: a bijection of alphabets induces an isomorphism. -/
def permIso (σ : Child b → Child b') (τ : Child b' → Child b) (h1 : ∀ i, τ (σ i) = i)
    (h2 : ∀ i, σ (τ i) = i) : PIso b b' :=
  ⟨mapPP σ, mapPP τ, mapPP_comp_id σ τ h1, mapPP_comp_id τ σ h2,
    mapPP_mul σ (fun x y e => by rw [← h1 x, e, h1])⟩

theorem permIso_childMap (σ : Child b → Child b') (τ : Child b' → Child b) (h1 : ∀ i, τ (σ i) = i)
    (h2 : ∀ i, σ (τ i) = i) (c : Child b) : childMap (permIso σ τ h1 h2) c = σ c := by
  have h := childMap_spec (permIso σ τ h1 h2) c
  have e : (pair [σ c] [] : PrefixPartial b') = pair [childMap (permIso σ τ h1 h2) c] [] := h
  exact (irred_single_injective e).symm

/-- **U7**: depth is preserved by letter maps. -/
theorem mapPP_depth (σ : Child b → Child b') (u : Word (Child b)) :
    Word.depth (mapL σ u) = Word.depth u := WordAlg.depth_mapL σ u

/-- **Labels change**: if `σ c = d ≠ c`, the induced automorphism moves the first-level
projection `pair [c] [c]` to `pair [d] [d]` and the generator `pair [c] []` to `pair [d] []`. -/
theorem perm_moves_label (σ τ : Child b → Child b) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ i, σ (τ i) = i)
    {c d : Child b} (hσ : σ c = d) (hcd : c ≠ d) :
    (permIso σ τ h1 h2).fwd (pair [c] [c]) = pair [d] [d] ∧ pair [d] [d] ≠ (pair [c] [c] : PrefixPartial b) ∧
    (permIso σ τ h1 h2).fwd (pair [c] []) = pair [d] [] := by
  refine ⟨by show pair [σ c] [σ c] = _; rw [hσ], fun e => hcd (pair_single_injective e).symm,
    by show pair [σ c] [] = _; rw [hσ]⟩

/-! ## §17. Classification of isomorphisms -/

theorem iso_fwd_fd (φ : PIso b b') : (u : Word (Child b)) → φ.fwd (pair u []) = pair (mapL (childMap φ) u) []
  | [] => φ.fwd_one
  | c :: u => by
    rw [pair_fwd_cons, φ.mul, childMap_spec, iso_fwd_fd φ u, fd_mul]
    rfl

/-- **Every isomorphism is induced by its child bijection**: `φ = mapPP (childMap φ)`. -/
theorem iso_eq_mapPP (φ : PIso b b') (p : PrefixPartial b) : φ.fwd p = mapPP (childMap φ) p := by
  cases p with
  | zero => exact φ.fwd_zero
  | pair u v =>
    have hv : φ.fwd (pair [] v) = pair [] (mapL (childMap φ) v) := by
      have e : (pair [] v : PrefixPartial b) = invP (pair v []) := rfl
      rw [e, φ.fwd_invP, iso_fwd_fd]
      rfl
    have e : φ.fwd (pair u v) = mulP (φ.fwd (pair u [])) (φ.fwd (pair [] v)) := by
      rw [← φ.mul, ← pair_factor]
    rw [e, iso_fwd_fd, hv, ← pair_factor]
    rfl

/-- **Uniqueness**: two isomorphisms agreeing on the irreducible generators agree everywhere. -/
theorem iso_determined (φ ψ : PIso b b') (h : ∀ c : Child b, φ.fwd (pair [c] []) = ψ.fwd (pair [c] []))
    (p : PrefixPartial b) : φ.fwd p = ψ.fwd p := by
  have hc : ∀ c, childMap φ c = childMap ψ c := fun c => by
    have e := h c
    rw [childMap_spec, childMap_spec] at e
    exact irred_single_injective e
  rw [iso_eq_mapPP φ, iso_eq_mapPP ψ]
  cases p with
  | zero => rfl
  | pair u v =>
    have e : ∀ w : Word (Child b), mapL (childMap φ) w = mapL (childMap ψ) w := fun w => by
      induction w with
      | nil => rfl
      | cons a w ih =>
        show childMap φ a :: mapL (childMap φ) w = childMap ψ a :: mapL (childMap ψ) w
        rw [hc a, ih]
    show pair (mapL (childMap φ) u) (mapL (childMap φ) v) = pair (mapL (childMap ψ) u) (mapL (childMap ψ) v)
    rw [e u, e v]

/-- **Automorphism classification**: every automorphism of `PrefixPartial b` is the
alphabet-permutation isomorphism of its child bijection. -/
theorem automorphism_classification (φ : PIso b b) :
    ∃ (σ τ : Child b → Child b) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ i, σ (τ i) = i),
      ∀ p, φ.fwd p = (permIso σ τ h1 h2).fwd p :=
  ⟨childMap φ, childMap φ.symm, childMap_symm_left φ, childMap_symm_right φ, iso_eq_mapPP φ⟩

/-! ## §20. Primitive edges of the reconstructed full-domain tree -/

/-- The reconstructed directed edge of a primitive edge `e : parent ⟶ sym :: parent`. -/
def edgeFD (e : Word.Edge (Child b)) : PrefixPartial b × PrefixPartial b := (pair e.parent [], pair e.child [])

/-- **K1**: every primitive edge has a reconstructed counterpart. -/
theorem edgeFD_parent (e : Word.Edge (Child b)) : ParentFD (edgeFD e).1 (edgeFD e).2 :=
  (parentFD_pair_iff _ _).mpr e.isParent

/-- **K2**: every reconstructed edge comes from a primitive edge. -/
theorem parentFD_edge {p q : PrefixPartial b} (h : ParentFD p q) :
    ∃ e : Word.Edge (Child b), edgeFD e = (p, q) := by
  obtain ⟨u, v, hu, hv, c, hc⟩ := parentFD_cases h
  exact ⟨Word.edgeTo u c, by rw [hu, hv, hc]; rfl⟩

/-- **K3/K5**: the correspondence is injective; already the child endpoint determines the edge. -/
theorem edgeFD_child_injective {e f : Word.Edge (Child b)} (h : (edgeFD e).2 = (edgeFD f).2) : e = f :=
  Word.Edge.eq_of_child (pair_inj h).1

theorem edgeFD_injective {e f : Word.Edge (Child b)} (h : edgeFD e = edgeFD f) : e = f :=
  edgeFD_child_injective (congrArg Prod.snd h)

/-- **K4** (surjectivity onto the reconstructed edges, with the generator recorded). -/
theorem edgeFD_generator (e : Word.Edge (Child b)) :
    (edgeFD e).2 = mulP (pair [e.sym] []) (edgeFD e).1 := by
  show pair e.child [] = mulP (pair [e.sym] []) (pair e.parent [])
  rw [fd_mul, e.incid]
  rfl

/-- **K6**: compatibility with root paths — the reconstructed edges of the root path of `w` are
consecutive `ParentFD` steps from `one` to `pair w []`. -/
theorem rootEdges_FD (w : Word (Child b)) :
    RootedRel.Anc ParentFD (one : PrefixPartial b) (pair w []) (Word.depth w) ∧
    ∀ e : Word.Edge (Child b), InL e (Word.rootEdges w) → ParentFD (edgeFD e).1 (edgeFD e).2 :=
  ⟨(anc_one_iff w _).mpr rfl, fun e _ => edgeFD_parent e⟩

/-! ## §22. Historical information -/

theorem fwdHist_injective : (u v : Word (Child b)) → fwdHist u = fwdHist v → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: u, c :: v, h => by
    injection h with h1 h2
    injection h1 with h3
    rw [h3, fwdHist_injective u v h2]

/-- **Forward histories are recorded exactly** by the reconstructed tree: on forward-only
histories evaluation is injective and lands in the full-domain tree at depth = history length. -/
theorem fwd_history_recorded (u v : Word (Child b)) (h : evalSym (fwdHist u) = evalSym (fwdHist v)) :
    fwdHist u = fwdHist v := by
  rw [evalSym_fwd, evalSym_fwd] at h
  rw [(pair_inj h).1]

/-- **Mixed histories are not recorded**: the nonempty history `R_c S_c` and the empty history have
the same value, hence the same reconstructed vertex and the same root path. -/
theorem mixed_history_lost (c : Child b) :
    [GenSym.bwd c, GenSym.fwd c] ≠ ([] : Word (GenSym b)) ∧
    evalSym [GenSym.bwd c, GenSym.fwd c] = evalSym [] ∧
    ∀ n, RootedRel.Anc ParentFD one (evalSym [GenSym.bwd c, GenSym.fwd c]) n ↔
      RootedRel.Anc ParentFD one (evalSym ([] : Word (GenSym b))) n :=
  ⟨(evalSym_not_injective c).2, (evalSym_not_injective c).1,
    fun n => by rw [(evalSym_not_injective c).1]⟩

/-- Some histories leave the full-domain tree altogether (`R_c` alone has no full domain). -/
theorem history_leaves_fd (c : Child b) : ¬ FullDomain (evalSym [GenSym.bwd c]) := by
  rw [fullDomain_iff]
  intro ⟨u, hu⟩
  have e : (pair [] [c] : PrefixPartial b) = pair u [] := by
    rw [← hu]
    exact (mulP_one _).symm
  exact nomatch (pair_inj e).2

/-! ## §23. Optional algebraic results -/

/-- **O1**: the unit group is trivial. -/
theorem units_trivial (p q : PrefixPartial b) (h1 : mulP p q = one) (h2 : mulP q p = one) :
    p = one ∧ q = one :=
  ⟨group_unit_iff p q h1 h2, group_unit_iff q p h2 h1⟩

/-- **O3/O4**: domain and range idempotents, and recovery of a nonzero element from its range
generator `pair u []`, domain generator `pair v []` and the inverse operation. -/
theorem domain_range_recovery (u v : Word (Child b)) :
    mulP (invP (pair u v)) (pair u v) = pair v v ∧ mulP (pair u v) (invP (pair u v)) = pair u u ∧
    pair u v = mulP (pair u []) (invP (pair v [])) :=
  ⟨invP_mulP_pair u v, mulP_invP_pair u v, pair_factor u v⟩


/-- **O2**: the natural partial order of the inverse semigroup (`p ≤ q :↔ p = e q` for an
idempotent `e`) on nonzero elements: `pair u v ≤ pair x y` iff both words are extended by the same
suffix. -/
theorem npo_pair_iff (u v x y : Word (Child b)) :
    (∃ e, IsIdem e ∧ pair u v = mulP e (pair x y)) ↔ ∃ z, u = appL x z ∧ v = appL y z := by
  constructor
  · intro ⟨e, he, h⟩
    cases (idem_iff e).mp he with
    | inl e0 => rw [e0] at h; exact nomatch h
    | inr e1 =>
      obtain ⟨w, hw⟩ := e1
      rw [hw, mulP_pair] at h
      cases hc : pcmp w x with
      | ext z =>
        rw [hc] at h
        have hx := pcmp_ext_spec w x z hc
        obtain ⟨h1, h2⟩ := pair_inj h
        exact ⟨[], by rw [h1, ← hx, appL_nil], by rw [h2, appL_nil]⟩
      | ret z =>
        rw [hc] at h
        have hw' := pcmp_ret_spec w x z hc
        obtain ⟨h1, h2⟩ := pair_inj h
        exact ⟨z, by rw [h1, hw'], h2⟩
      | incomp => rw [hc] at h; exact nomatch h
  · intro ⟨z, hu, hv⟩
    refine ⟨pair u u, idem_pair_self u, ?_⟩
    rw [hu, hv]
    exact (mulP_ret (appL x z) x z y).symm

/-- **O9**: no single child direction is selected by the algebraic laws: every property of
elements that is invariant under all automorphisms and holds for the generator `pair [c] []` also
holds for `pair [d] []`, as soon as some alphabet bijection sends `c` to `d`. -/
theorem no_algebraic_selection (Q : PrefixPartial b → Prop)
    (hQ : ∀ (φ : PIso b b) (p : PrefixPartial b), Q p → Q (φ.fwd p))
    (σ τ : Child b → Child b) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ i, σ (τ i) = i)
    {c d : Child b} (hσ : σ c = d) (hc : Q (pair [c] [])) : Q (pair [d] []) := by
  have e : (permIso σ τ h1 h2).fwd (pair [c] []) = pair [d] [] := by
    show pair [σ c] [] = pair [d] []
    rw [hσ]
  rw [← e]
  exact hQ _ _ hc

/-! ## O10. The idempotent semilattice alone has more automorphisms -/

/-- A **local twist** of the prefix tree: below the first-level vertex `[c]` the second letter is
changed by `s`; all other words are fixed. -/
def twistWord (c : Child b) (s : Child b → Child b) : Word (Child b) → Word (Child b)
  | [] => []
  | [x] => [x]
  | x :: y :: z => if x = c then x :: s y :: z else x :: y :: z

theorem twist_appL (c : Child b) (s : Child b → Child b) (x y : Child b) (v z : Word (Child b)) :
    twistWord c s (appL (x :: y :: v) z) = appL (twistWord c s (x :: y :: v)) z := by
  show (if x = c then x :: s y :: appL v z else x :: y :: appL v z) =
    appL (if x = c then x :: s y :: v else x :: y :: v) z
  cases Child.decEq x c with
  | isTrue h => rw [ite_eq_left h, ite_eq_left h]; rfl
  | isFalse h => rw [ite_eq_right h, ite_eq_right h]; rfl

theorem twist_invol (c : Child b) (s : Child b → Child b) (hs : ∀ a, s (s a) = a) :
    (w : Word (Child b)) → twistWord c s (twistWord c s w) = w
  | [] => rfl
  | [x] => rfl
  | x :: y :: z => by
    cases Child.decEq x c with
    | isTrue h =>
      show twistWord c s (if x = c then x :: s y :: z else x :: y :: z) = x :: y :: z
      rw [ite_eq_left h]
      show (if x = c then x :: s (s y) :: z else x :: s y :: z) = x :: y :: z
      rw [ite_eq_left h, hs]
    | isFalse h =>
      show twistWord c s (if x = c then x :: s y :: z else x :: y :: z) = x :: y :: z
      rw [ite_eq_right h]
      show (if x = c then x :: s y :: z else x :: y :: z) = x :: y :: z
      rw [ite_eq_right h]

theorem twist_head (c : Child b) (s : Child b → Child b) (x : Child b) (z : Word (Child b)) :
    ∃ z', twistWord c s (x :: z) = x :: z' := by
  cases z with
  | nil => exact ⟨[], rfl⟩
  | cons y z =>
    show ∃ z', (if x = c then x :: s y :: z else x :: y :: z) = x :: z'
    cases Child.decEq x c with
    | isTrue h => rw [ite_eq_left h]; exact ⟨_, rfl⟩
    | isFalse h => rw [ite_eq_right h]; exact ⟨_, rfl⟩

theorem twist_prefDesc (c : Child b) (s : Child b → Child b) {v u : Word (Child b)} (h : PrefDesc v u) :
    PrefDesc (twistWord c s v) (twistWord c s u) := by
  obtain ⟨z, hz⟩ := h
  rw [hz]
  cases v with
  | nil => exact prefDesc_nil _
  | cons x v =>
    cases v with
    | nil =>
      obtain ⟨z', hz'⟩ := twist_head c s x z
      exact ⟨z', hz'⟩
    | cons y v => exact ⟨z, twist_appL c s x y v z⟩

/-- The twist is an order automorphism of the idempotent tree (both directions). -/
theorem twist_order_iff (c : Child b) (s : Child b → Child b) (hs : ∀ a, s (s a) = a) (v u : Word (Child b)) :
    PrefDesc v u ↔ PrefDesc (twistWord c s v) (twistWord c s u) :=
  ⟨twist_prefDesc c s, fun h => by
    have h' := twist_prefDesc c s h
    rw [twist_invol c s hs, twist_invol c s hs] at h'
    exact h'⟩

/-- **O10 (positive answer)**: if the child alphabet admits an involution `s` moving some letter
`a` (possible iff `b ≥ 2`), the twist below `[c]` is an automorphism of the idempotent order which
is **not** induced by any automorphism of `PrefixPartial b`.  Hence the full inverse-monoid
laws carry reconstruction information absent from the idempotent semilattice alone. -/
theorem semilattice_extra_automorphism (c a : Child b) (s : Child b → Child b) (hs : ∀ x, s (s x) = x)
    (ha : s a ≠ a) :
    (∀ v u : Word (Child b), ILE (pair u u) (pair v v) ↔
        ILE (pair (twistWord c s u) (twistWord c s u)) (pair (twistWord c s v) (twistWord c s v))) ∧
    (∀ w, twistWord c s (twistWord c s w) = w) ∧
    ¬ ∃ φ : PIso b b, ∀ u, φ.fwd (pair u u) = pair (twistWord c s u) (twistWord c s u) := by
  refine ⟨fun v u => by rw [ile_pair_iff, ile_pair_iff]; exact twist_order_iff c s hs v u,
    twist_invol c s hs, fun ⟨φ, hφ⟩ => ?_⟩
  have hfix : ∀ x : Child b, childMap φ x = x := fun x => by
    have e := hφ [x]
    rw [iso_eq_mapPP] at e
    have e' : ([childMap φ x] : Word (Child b)) = [x] := (pair_inj e).1
    injection e'
  have e := hφ [c, a]
  rw [iso_eq_mapPP] at e
  have e1 : ([childMap φ c, childMap φ a] : Word (Child b)) = twistWord c s [c, a] := (pair_inj e).1
  rw [hfix, hfix] at e1
  have e2 : twistWord c s [c, a] = [c, s a] := by
    show (if c = c then [c, s a] else [c, a]) = [c, s a]
    rw [ite_eq_left rfl]
  rw [e2] at e1
  injection e1 with _ e3
  injection e3 with e4 _
  exact ha e4.symm

end PrefixPartial

end LocalStar

end
