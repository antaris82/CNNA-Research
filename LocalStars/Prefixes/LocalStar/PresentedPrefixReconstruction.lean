module

public import LocalStar.PresentedPrefixEquivalence
public import LocalStar.PrefixTreeIsomorphisms

@[expose] public section

/-!
# Task 28 — transport of the Task 27 reconstruction to the presented algebra

Source dependencies: `LocalStar.PresentedPrefixEquivalence` and the scalar-free Task 27 module
`LocalStar.PrefixTreeIsomorphisms` (hence `FullDomainTree`, `IdempotentTree`, `PrefixMorphisms`).
No scalar, operator or resistance module.

Every notion below is **defined on the presented algebra from `mulQ`, `oneQ`, `zeroQ`, `invQ`
alone** (no word labels), and then identified through the isomorphism `presIso` with the Task 27
notion:

* full-domain elements `FullDomainQ`, irreducible full-domain nonunits `IsIrredQ`, the parent
  relation `ParentQ`, the full-domain carrier `FDQ b`, root, branching, counted ancestry, depth,
  primitive edges; the reconstructed tree is isomorphic to the original word tree
  (`presTree_iso`) and agrees with the Task 27 full-domain tree (`presTree_agrees`);
* idempotents, the idempotent order, maximal proper idempotents and their bijection with the
  generator alphabet;
* isomorphisms of presented algebras `PresAlgIso b b'`, arity invariance
  (`presented_arity_invariant`), alphabet automorphisms and the automorphism classification;
* the intrinsic length `lenQ` (L1–L4, uniqueness, attained values for `b ≥ 1`, the case `b = 0`,
  and the unary identification with `(TreeN, +)`).
-/

open TreeN ListOps

namespace LocalStar

namespace PresentedPrefix

open RawPrefixTerm

variable {b : TreeN}

/-! ## Identification lemmas -/

theorem evalPresented_fwdWordQ (u : Word (Child b)) :
    evalPresented (fwdWordQ u) = PrefixPartial.pair u [] := evalRaw_fwdWord u

theorem evalPresented_nfQ (u v : Word (Child b)) : evalPresented (nfQ u v) = PrefixPartial.pair u v :=
  evalRaw_nfTerm u v

theorem eq_iff_eval (x : PresentedPrefix b) (p : PrefixPartial b) : x = ofPP p ↔ evalPresented x = p :=
  ⟨fun h => by rw [h, evalPresented_ofPP], fun h => by rw [← h, ofPP_evalPresented]⟩

theorem eq_fwdWordQ_iff (x : PresentedPrefix b) (u : Word (Child b)) :
    x = fwdWordQ u ↔ evalPresented x = PrefixPartial.pair u [] :=
  ⟨fun h => by rw [h, evalPresented_fwdWordQ],
    fun h => evalPresented_injective (by rw [h, evalPresented_fwdWordQ])⟩

theorem fwdWordQ_appL (u v : Word (Child b)) : fwdWordQ (appL u v) = mulQ (fwdWordQ u) (fwdWordQ v) :=
  evalPresented_injective (by
    rw [evalPresented_mulQ, evalPresented_fwdWordQ, evalPresented_fwdWordQ, evalPresented_fwdWordQ]
    exact (PrefixPartial.fwd_mul u v).symm)

theorem fwdWordQ_single (c : Child b) : fwdWordQ [c] = fwdQ c := mulQ_oneQ (fwdQ c)

/-! ## §16. Full-domain elements -/

/-- **Full-domain elements**, defined from the presented operations only. -/
def FullDomainQ (x : PresentedPrefix b) : Prop := mulQ (invQ x) x = oneQ

theorem fullDomainQ_iff_eval (x : PresentedPrefix b) :
    FullDomainQ x ↔ PrefixPartial.FullDomain (evalPresented x) := by
  constructor
  · intro h
    show PrefixPartial.mulP (PrefixPartial.invP (evalPresented x)) (evalPresented x) = PrefixPartial.one
    rw [← evalPresented_invQ, ← evalPresented_mulQ, h]
    rfl
  · intro h
    exact evalPresented_injective (by rw [evalPresented_mulQ, evalPresented_invQ]; exact h)

/-- The full-domain elements are exactly the forward words. -/
theorem fullDomainQ_iff (x : PresentedPrefix b) : FullDomainQ x ↔ ∃ u, x = fwdWordQ u := by
  rw [fullDomainQ_iff_eval, PrefixPartial.fullDomain_iff]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, (eq_fwdWordQ_iff x u).mpr hu⟩, fun ⟨u, hu⟩ => ⟨u, (eq_fwdWordQ_iff x u).mp hu⟩⟩

theorem fullDomainQ_fwdWordQ (u : Word (Child b)) : FullDomainQ (fwdWordQ u) :=
  (fullDomainQ_iff _).mpr ⟨u, rfl⟩

theorem fullDomainQ_mul {x y : PresentedPrefix b} (hx : FullDomainQ x) (hy : FullDomainQ y) :
    FullDomainQ (mulQ x y) := by
  obtain ⟨u, hu⟩ := (fullDomainQ_iff x).mp hx
  obtain ⟨v, hv⟩ := (fullDomainQ_iff y).mp hy
  rw [hu, hv, ← fwdWordQ_appL]
  exact fullDomainQ_fwdWordQ _

/-- **Irreducible full-domain nonunits**, defined from the presented multiplication only. -/
def IsIrredQ (g : PresentedPrefix b) : Prop :=
  FullDomainQ g ∧ g ≠ oneQ ∧ ∀ p q, FullDomainQ p → FullDomainQ q → g = mulQ p q → p = oneQ ∨ q = oneQ

theorem isIrredQ_iff_eval (g : PresentedPrefix b) : IsIrredQ g ↔ PrefixPartial.IsIrred (evalPresented g) := by
  constructor
  · intro ⟨hg, h1, h⟩
    refine ⟨(fullDomainQ_iff_eval g).mp hg, fun e => h1 (evalPresented_injective e), fun p q hp hq he => ?_⟩
    have hp' : FullDomainQ (ofPP p) := (fullDomainQ_iff_eval _).mpr (by rw [evalPresented_ofPP]; exact hp)
    have hq' : FullDomainQ (ofPP q) := (fullDomainQ_iff_eval _).mpr (by rw [evalPresented_ofPP]; exact hq)
    have hge : g = mulQ (ofPP p) (ofPP q) :=
      evalPresented_injective (by rw [evalPresented_mulQ, evalPresented_ofPP, evalPresented_ofPP]; exact he)
    cases h _ _ hp' hq' hge with
    | inl e => exact Or.inl (by rw [← evalPresented_ofPP p, e]; rfl)
    | inr e => exact Or.inr (by rw [← evalPresented_ofPP q, e]; rfl)
  · intro ⟨hg, h1, h⟩
    refine ⟨(fullDomainQ_iff_eval g).mpr hg, fun e => h1 (by rw [e]; rfl), fun p q hp hq he => ?_⟩
    have := h (evalPresented p) (evalPresented q) ((fullDomainQ_iff_eval p).mp hp) ((fullDomainQ_iff_eval q).mp hq)
      (by rw [he, evalPresented_mulQ])
    cases this with
    | inl e => exact Or.inl (evalPresented_injective e)
    | inr e => exact Or.inr (evalPresented_injective e)

/-- **The irreducible full-domain nonunits are exactly the forward generators.** -/
theorem isIrredQ_iff (g : PresentedPrefix b) : IsIrredQ g ↔ ∃ c, g = fwdQ c := by
  rw [isIrredQ_iff_eval, PrefixPartial.irred_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, evalPresented_injective hc⟩, fun ⟨c, hc⟩ => ⟨c, by rw [hc]; rfl⟩⟩

theorem fwdQ_injective {c d : Child b} (h : (fwdQ c : PresentedPrefix b) = fwdQ d) : c = d := by
  have e := congrArg evalPresented h
  injection e with e1 _
  injection e1

/-- **The algebraic parent relation**: `y = g x` for an irreducible `g` and full-domain `x`. -/
def ParentQ (x y : PresentedPrefix b) : Prop := FullDomainQ x ∧ ∃ g, IsIrredQ g ∧ y = mulQ g x

theorem parentQ_iff_eval (x y : PresentedPrefix b) :
    ParentQ x y ↔ PrefixPartial.ParentFD (evalPresented x) (evalPresented y) := by
  constructor
  · intro ⟨hx, g, hg, hy⟩
    exact ⟨(fullDomainQ_iff_eval x).mp hx, evalPresented g, (isIrredQ_iff_eval g).mp hg,
      by rw [hy, evalPresented_mulQ]⟩
  · intro ⟨hx, g, hg, hy⟩
    refine ⟨(fullDomainQ_iff_eval x).mpr hx, ofPP g,
      (isIrredQ_iff_eval _).mpr (by rw [evalPresented_ofPP]; exact hg), evalPresented_injective ?_⟩
    rw [evalPresented_mulQ, evalPresented_ofPP]
    exact hy

theorem parentQ_fwdWordQ_iff (u v : Word (Child b)) :
    ParentQ (fwdWordQ u) (fwdWordQ v) ↔ Word.IsParent u v := by
  rw [parentQ_iff_eval, evalPresented_fwdWordQ, evalPresented_fwdWordQ]
  exact PrefixPartial.parentFD_pair_iff u v

/-! ## The full-domain carrier and the reconstructed rooted tree -/

/-- The full-domain submonoid of the presented algebra as a carrier. -/
structure FDQ (b : TreeN) where
  val : PresentedPrefix b
  fd : FullDomainQ val

theorem FDQ.ext {x y : FDQ b} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The vertex of the word `u`. -/
def wordQ (u : Word (Child b)) : FDQ b := ⟨fwdWordQ u, fullDomainQ_fwdWordQ u⟩

/-- The word address of a full-domain element (read off through the isomorphism). -/
def qWord (x : FDQ b) : Word (Child b) := PrefixPartial.leftWord (evalPresented x.val)

/-- The algebraic root. -/
def oneFDQ : FDQ b := ⟨oneQ, mulQ_oneQ (invQ oneQ)⟩

/-- Multiplication of full-domain elements. -/
def mulFDQ (x y : FDQ b) : FDQ b := ⟨mulQ x.val y.val, fullDomainQ_mul x.fd y.fd⟩

/-- The parent relation on the carrier. -/
def ParentQS (x y : FDQ b) : Prop := ParentQ x.val y.val

theorem qWord_wordQ (u : Word (Child b)) : qWord (wordQ u) = u := by
  show PrefixPartial.leftWord (evalPresented (fwdWordQ u)) = u
  rw [evalPresented_fwdWordQ]
  rfl

theorem qWord_spec (x : FDQ b) : x.val = fwdWordQ (qWord x) := by
  obtain ⟨u, hu⟩ := (fullDomainQ_iff x.val).mp x.fd
  have h : qWord x = u := by
    show PrefixPartial.leftWord (evalPresented x.val) = u
    rw [hu, evalPresented_fwdWordQ]
    rfl
  rw [h, hu]

theorem wordQ_qWord (x : FDQ b) : wordQ (qWord x) = x := FDQ.ext (qWord_spec x).symm

theorem wordQ_nil : (wordQ [] : FDQ b) = oneFDQ := rfl

theorem qWord_mulFDQ (x y : FDQ b) : qWord (mulFDQ x y) = appL (qWord x) (qWord y) := by
  have h : (mulFDQ x y).val = fwdWordQ (appL (qWord x) (qWord y)) := by
    show mulQ x.val y.val = _
    rw [fwdWordQ_appL, ← qWord_spec, ← qWord_spec]
  rw [← qWord_wordQ (appL (qWord x) (qWord y))]
  exact congrArg qWord (FDQ.ext h)

theorem parentQS_wordQ_iff (u v : Word (Child b)) : Word.IsParent u v ↔ ParentQS (wordQ u) (wordQ v) :=
  (parentQ_fwdWordQ_iff u v).symm

/-- **The reconstructed rooted tree is the original word tree**: vertex bijection, root, and edges
in both directions. -/
theorem presTree_iso :
    (∀ u : Word (Child b), qWord (wordQ u) = u) ∧ (∀ x : FDQ b, wordQ (qWord x) = x) ∧
    (wordQ [] : FDQ b).val = oneQ ∧
    (∀ u v : Word (Child b), Word.IsParent u v ↔ ParentQS (wordQ u) (wordQ v)) :=
  ⟨qWord_wordQ, wordQ_qWord, rfl, parentQS_wordQ_iff⟩

/-- The map to the Task 27 full-domain carrier. -/
def toFDStar (x : FDQ b) : PrefixPartial.FDStar b := ⟨evalPresented x.val, (fullDomainQ_iff_eval _).mp x.fd⟩

/-- The inverse map from the Task 27 full-domain carrier. -/
def ofFDStar (x : PrefixPartial.FDStar b) : FDQ b :=
  ⟨ofPP x.val, (fullDomainQ_iff_eval _).mpr (by rw [evalPresented_ofPP]; exact x.fd)⟩

/-- **Agreement with the Task 27 reconstruction**: `toFDStar` is a bijection onto `FDStar b`,
sending `wordQ u` to `wordFD u` and `ParentQS` to `ParentFDS`. -/
theorem presTree_agrees :
    (∀ x : FDQ b, ofFDStar (toFDStar x) = x) ∧ (∀ y : PrefixPartial.FDStar b, toFDStar (ofFDStar y) = y) ∧
    (∀ u : Word (Child b), toFDStar (wordQ u) = PrefixPartial.wordFD u) ∧
    (∀ x y : FDQ b, ParentQS x y ↔ PrefixPartial.ParentFDS (toFDStar x) (toFDStar y)) :=
  ⟨fun x => FDQ.ext (ofPP_evalPresented x.val), fun y => PrefixPartial.FDStar.ext (evalPresented_ofPP y.val),
    fun u => PrefixPartial.FDStar.ext (evalPresented_fwdWordQ u), fun x y => parentQ_iff_eval x.val y.val⟩

/-- **Root**: the root has no parent, and it is the only full-domain element without a parent. -/
theorem root_characterization :
    (∀ p : PresentedPrefix b, ¬ ParentQ p oneQ) ∧
    (∀ q : PresentedPrefix b, FullDomainQ q → (∀ p, ¬ ParentQ p q) → q = oneQ) := by
  refine ⟨fun p h => PrefixPartial.one_no_parentFD (evalPresented p) ((parentQ_iff_eval p oneQ).mp h),
    fun q hq hno => evalPresented_injective (PrefixPartial.root_unique ((fullDomainQ_iff_eval q).mp hq)
      (fun p hp => hno (ofPP p) ((parentQ_iff_eval _ _).mpr (by rw [evalPresented_ofPP]; exact hp))))⟩

/-- **Branching**: the children of a full-domain `p` are exactly the `S_c p`, injectively in `c`. -/
theorem presented_branching {p : PresentedPrefix b} (hp : FullDomainQ p) :
    (∀ c : Child b, ParentQ p (mulQ (fwdQ c) p)) ∧
    (∀ q, ParentQ p q → ∃ c : Child b, q = mulQ (fwdQ c) p) ∧
    (∀ c d : Child b, mulQ (fwdQ c) p = mulQ (fwdQ d) p → c = d) := by
  refine ⟨fun c => ⟨hp, fwdQ c, (isIrredQ_iff _).mpr ⟨c, rfl⟩, rfl⟩, fun q ⟨_, g, hg, hq⟩ => ?_,
    fun c d h => ?_⟩
  · obtain ⟨c, hc⟩ := (isIrredQ_iff g).mp hg
    exact ⟨c, by rw [hq, hc]⟩
  · have e := congrArg evalPresented h
    rw [evalPresented_mulQ, evalPresented_mulQ] at e
    exact (PrefixPartial.fd_branching ((fullDomainQ_iff_eval p).mp hp)).2.2 c d e

/-- **Finite ancestry**: counted ancestry in the reconstructed tree is counted ancestry in the
original word tree. -/
theorem presTree_anc (u v : Word (Child b)) (n : TreeN) :
    RootedRel.Anc Word.IsParent u v n ↔ RootedRel.Anc ParentQS (wordQ u) (wordQ v) n :=
  RootedRel.anc_transport wordQ qWord qWord_wordQ wordQ_qWord parentQS_wordQ_iff u v n

/-- **Tree depth**: `wordQ u` is reached from the root in exactly `Word.depth u` steps. -/
theorem presTree_depth (u : Word (Child b)) (n : TreeN) :
    RootedRel.Anc ParentQS oneFDQ (wordQ u) n ↔ n = Word.depth u := by
  rw [← wordQ_nil, ← presTree_anc, PrefixWord.anc_isParent_iff]
  constructor
  · intro ⟨l, hl, hn⟩
    rw [← hn, hl, appL_nil]
  · intro hn
    exact ⟨u, (appL_nil u).symm, hn.symm⟩

/-- No directed cycles. -/
theorem presTree_no_cycle (x : FDQ b) (n : TreeN) : ¬ RootedRel.Anc ParentQS x x (succ n) := fun h => by
  rw [← wordQ_qWord x, ← presTree_anc, PrefixWord.anc_isParent_iff] at h
  obtain ⟨l, hl, hn⟩ := h
  rw [WordAlg.appL_eq_self hl.symm] at hn
  exact nomatch hn

/-- The reconstructed edge of a primitive edge. -/
def edgeQ (e : Word.Edge (Child b)) : FDQ b × FDQ b := (wordQ e.parent, wordQ e.child)

/-- **Primitive edges**: every primitive edge gives a reconstructed edge, every reconstructed edge
comes from a primitive edge, injectively; the generator `S_c` is recorded. -/
theorem presTree_edges :
    (∀ e : Word.Edge (Child b), ParentQS (edgeQ e).1 (edgeQ e).2) ∧
    (∀ x y : FDQ b, ParentQS x y → ∃ e : Word.Edge (Child b), edgeQ e = (x, y)) ∧
    (∀ e f : Word.Edge (Child b), edgeQ e = edgeQ f → e = f) ∧
    (∀ e : Word.Edge (Child b), (edgeQ e).2.val = mulQ (fwdQ e.sym) (edgeQ e).1.val) := by
  refine ⟨fun e => (parentQS_wordQ_iff _ _).mp e.isParent, fun x y h => ?_, fun e f h => ?_, fun e => ?_⟩
  · rw [← wordQ_qWord x, ← wordQ_qWord y] at h
    obtain ⟨c, hc⟩ := (parentQS_wordQ_iff _ _).mpr h
    refine ⟨Word.edgeTo (qWord x) c, ?_⟩
    show (wordQ (qWord x), wordQ (c :: qWord x)) = (x, y)
    rw [← hc, wordQ_qWord, wordQ_qWord]
  · have a : qWord (wordQ e.child) = qWord (wordQ f.child) := congrArg (fun p => qWord p.2) h
    exact Word.Edge.eq_of_child ((qWord_wordQ e.child).symm.trans (a.trans (qWord_wordQ f.child)))
  · show fwdWordQ e.child = mulQ (fwdQ e.sym) (fwdWordQ e.parent)
    rw [e.incid]
    rfl

/-! ## §17. Idempotents, their order and maximal proper idempotents -/

/-- Idempotents of the presented algebra. -/
def IsIdemQ (x : PresentedPrefix b) : Prop := mulQ x x = x

theorem isIdemQ_iff_eval (x : PresentedPrefix b) : IsIdemQ x ↔ PrefixPartial.IsIdem (evalPresented x) :=
  ⟨fun h => by
      show PrefixPartial.mulP (evalPresented x) (evalPresented x) = evalPresented x
      rw [← evalPresented_mulQ, h],
    fun h => evalPresented_injective (by rw [evalPresented_mulQ]; exact h)⟩

/-- **Idempotent classification**: `zero` and the `S(u) R(u)`. -/
theorem isIdemQ_iff (x : PresentedPrefix b) : IsIdemQ x ↔ x = zeroQ ∨ ∃ u, x = nfQ u u := by
  rw [isIdemQ_iff_eval, PrefixPartial.idem_iff]
  constructor
  · intro h
    cases h with
    | inl h => exact Or.inl (evalPresented_injective h)
    | inr h =>
      obtain ⟨u, hu⟩ := h
      exact Or.inr ⟨u, evalPresented_injective (by rw [hu, evalPresented_nfQ])⟩
  · intro h
    cases h with
    | inl h => exact Or.inl (by rw [h]; rfl)
    | inr h =>
      obtain ⟨u, hu⟩ := h
      exact Or.inr ⟨u, by rw [hu, evalPresented_nfQ]⟩

/-- **The intrinsic idempotent order** `S(u)R(u) ≤ S(v)R(v)` (i.e. `e f = e`) iff `v` is a prefix
of `u`. -/
theorem idemQ_le_iff (u v : Word (Child b)) : mulQ (nfQ u u) (nfQ v v) = nfQ u u ↔ ∃ z, u = appL v z := by
  rw [← PrefixPartial.idem_le_iff]
  constructor
  · intro h
    have e := congrArg evalPresented h
    rw [evalPresented_mulQ, evalPresented_nfQ, evalPresented_nfQ] at e
    exact e
  · intro h
    exact evalPresented_injective (by rw [evalPresented_mulQ, evalPresented_nfQ, evalPresented_nfQ]; exact h)

/-- Maximal proper idempotents, defined without word labels. -/
def MaxProperIdemQ (e : PresentedPrefix b) : Prop :=
  IsIdemQ e ∧ e ≠ zeroQ ∧ e ≠ oneQ ∧ ∀ f, IsIdemQ f → mulQ e f = e → f ≠ oneQ → f = e

theorem maxProperIdemQ_iff_eval (e : PresentedPrefix b) :
    MaxProperIdemQ e ↔ PrefixPartial.MaxProperIdem (evalPresented e) := by
  constructor
  · intro ⟨hi, hz, h1, hm⟩
    refine ⟨(isIdemQ_iff_eval e).mp hi, fun h => hz (evalPresented_injective h),
      fun h => h1 (evalPresented_injective h), fun f hf hef hf1 => ?_⟩
    have := hm (ofPP f) ((isIdemQ_iff_eval _).mpr (by rw [evalPresented_ofPP]; exact hf))
      (evalPresented_injective (by rw [evalPresented_mulQ, evalPresented_ofPP]; exact hef))
      (fun h => hf1 (by rw [← evalPresented_ofPP f, h]; rfl))
    rw [← this, evalPresented_ofPP]
  · intro ⟨hi, hz, h1, hm⟩
    refine ⟨(isIdemQ_iff_eval e).mpr hi, fun h => hz (by rw [h]; rfl), fun h => h1 (by rw [h]; rfl),
      fun f hf hef hf1 => evalPresented_injective ?_⟩
    exact hm (evalPresented f) ((isIdemQ_iff_eval f).mp hf) (by rw [← evalPresented_mulQ, hef])
      (fun h => hf1 (evalPresented_injective h))

theorem evalPresented_fwd_bwd (c : Child b) :
    evalPresented (mulQ (fwdQ c) (bwdQ c)) = PrefixPartial.pair [c] [c] :=
  (PrefixPartial.fwd_bwd_noncomm c).2.1

/-- **Maximal proper idempotents** are exactly the `S_c R_c`. -/
theorem maxProperIdemQ_iff (e : PresentedPrefix b) : MaxProperIdemQ e ↔ ∃ c, e = mulQ (fwdQ c) (bwdQ c) := by
  rw [maxProperIdemQ_iff_eval, PrefixPartial.maxProperIdem_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, evalPresented_injective (by rw [hc, evalPresented_fwd_bwd])⟩,
    fun ⟨c, hc⟩ => ⟨c, by rw [hc, evalPresented_fwd_bwd]⟩⟩

/-- **Branching reconstruction**: `c ↦ S_c R_c` is a bijection from the generator alphabet onto the
maximal proper idempotents; they are pairwise orthogonal; and the range map `g ↦ g g⁻¹` sends the
irreducibles onto them. -/
theorem branching_reconstruction :
    (∀ c : Child b, MaxProperIdemQ (mulQ (fwdQ c) (bwdQ c))) ∧
    (∀ e : PresentedPrefix b, MaxProperIdemQ e → ∃ c, e = mulQ (fwdQ c) (bwdQ c)) ∧
    (∀ c d : Child b, mulQ (fwdQ c) (bwdQ c) = (mulQ (fwdQ d) (bwdQ d) : PresentedPrefix b) → c = d) ∧
    (∀ c d : Child b, c ≠ d → mulQ (mulQ (fwdQ c) (bwdQ c)) (mulQ (fwdQ d) (bwdQ d)) = zeroQ) ∧
    (∀ g : PresentedPrefix b, IsIrredQ g → MaxProperIdemQ (mulQ g (invQ g))) := by
  refine ⟨fun c => (maxProperIdemQ_iff _).mpr ⟨c, rfl⟩, fun e h => (maxProperIdemQ_iff e).mp h,
    fun c d h => ?_, fun c d h => ?_, fun g hg => ?_⟩
  · have e := congrArg evalPresented h
    rw [evalPresented_fwd_bwd, evalPresented_fwd_bwd] at e
    exact PrefixPartial.pair_single_injective e
  · exact evalPresented_injective (by
      rw [evalPresented_mulQ, evalPresented_fwd_bwd, evalPresented_fwd_bwd]
      exact PrefixPartial.maxProperIdem_orth h)
  · obtain ⟨c, hc⟩ := (isIrredQ_iff g).mp hg
    rw [hc]
    exact (maxProperIdemQ_iff _).mpr ⟨c, rfl⟩

/-! ## Isomorphisms of presented algebras, arity invariance, automorphisms -/

/-- An isomorphism `PresentedPrefix b ≅ PresentedPrefix b'` of the **unmarked** algebras: mutually
inverse maps, the forward map multiplicative.  No generator correspondence is assumed. -/
structure PresAlgIso (b b' : TreeN) where
  fwd : PresentedPrefix b → PresentedPrefix b'
  bwd : PresentedPrefix b' → PresentedPrefix b
  bf : ∀ x, bwd (fwd x) = x
  fb : ∀ y, fwd (bwd y) = y
  mul : ∀ x y, fwd (mulQ x y) = mulQ (fwd x) (fwd y)

namespace PresAlgIso

variable {b' : TreeN}

/-- Transport to a Task 27 isomorphism `PrefixPartial b ≅ PrefixPartial b'`. -/
def toPIso (ψ : PresAlgIso b b') : PrefixPartial.PIso b b' :=
  ⟨fun p => evalPresented (ψ.fwd (ofPP p)), fun q => evalPresented (ψ.bwd (ofPP q)),
    fun p => show evalPresented (ψ.bwd (ofPP (evalPresented (ψ.fwd (ofPP p))))) = p by
      rw [ofPP_evalPresented, ψ.bf, evalPresented_ofPP],
    fun q => show evalPresented (ψ.fwd (ofPP (evalPresented (ψ.bwd (ofPP q))))) = q by
      rw [ofPP_evalPresented, ψ.fb, evalPresented_ofPP],
    fun p q => show evalPresented (ψ.fwd (ofPP (PrefixPartial.mulP p q))) =
        PrefixPartial.mulP (evalPresented (ψ.fwd (ofPP p))) (evalPresented (ψ.fwd (ofPP q))) by
      rw [ofPP_mul, ψ.mul, evalPresented_mulQ]⟩

/-- Transport of a Task 27 isomorphism to the presented algebras. -/
def ofPIso (φ : PrefixPartial.PIso b b') : PresAlgIso b b' :=
  ⟨fun x => ofPP (φ.fwd (evalPresented x)), fun y => ofPP (φ.bwd (evalPresented y)),
    fun x => show ofPP (φ.bwd (evalPresented (ofPP (φ.fwd (evalPresented x))))) = x by
      rw [evalPresented_ofPP, φ.bf, ofPP_evalPresented],
    fun y => show ofPP (φ.fwd (evalPresented (ofPP (φ.bwd (evalPresented y))))) = y by
      rw [evalPresented_ofPP, φ.fb, ofPP_evalPresented],
    fun x y => show ofPP (φ.fwd (evalPresented (mulQ x y))) =
        mulQ (ofPP (φ.fwd (evalPresented x))) (ofPP (φ.fwd (evalPresented y))) by
      rw [evalPresented_mulQ, φ.mul, ofPP_mul]⟩

theorem toPIso_fwd (ψ : PresAlgIso b b') (x : PresentedPrefix b) :
    ψ.toPIso.fwd (evalPresented x) = evalPresented (ψ.fwd x) := by
  show evalPresented (ψ.fwd (ofPP (evalPresented x))) = _
  rw [ofPP_evalPresented]

end PresAlgIso

/-- **Arity invariance**: `PresentedPrefix b ≅ PresentedPrefix b'` forces `b = b'`. -/
theorem presented_arity_invariant {b' : TreeN} (ψ : PresAlgIso b b') : b = b' :=
  PrefixPartial.arity_invariant ψ.toPIso

theorem evalRaw_mapRaw {b' : TreeN} (σ : Child b → Child b') (hσ : ∀ x y, σ x = σ y → x = y) :
    (t : RawPrefixTerm b) → evalRaw (mapRaw σ t) = PrefixPartial.mapPP σ (evalRaw t)
  | RawPrefixTerm.zero => rfl
  | RawPrefixTerm.one => rfl
  | RawPrefixTerm.fwd _ => rfl
  | RawPrefixTerm.bwd _ => rfl
  | RawPrefixTerm.mul t u => by
    show PrefixPartial.mulP (evalRaw (mapRaw σ t)) (evalRaw (mapRaw σ u)) = _
    rw [evalRaw_mapRaw σ hσ t, evalRaw_mapRaw σ hσ u]
    exact (PrefixPartial.mapPP_mul σ hσ _ _).symm

/-- The presented map induced by an injective letter map (descended from `mapRaw`). -/
def mapQ {b' : TreeN} (σ : Child b → Child b') (hσ : ∀ x y, σ x = σ y → x = y) :
    PresentedPrefix b → PresentedPrefix b' :=
  Quotient.lift (fun t => mk (mapRaw σ t)) (fun _ _ h => mk_sound (mapRaw_rel σ hσ h))

theorem evalPresented_mapQ {b' : TreeN} (σ : Child b → Child b') (hσ : ∀ x y, σ x = σ y → x = y)
    (x : PresentedPrefix b) : evalPresented (mapQ σ hσ x) = PrefixPartial.mapPP σ (evalPresented x) := by
  induction x using ind
  exact evalRaw_mapRaw σ hσ _

theorem inj_of_left_inv {b' : TreeN} {σ : Child b → Child b'} {τ : Child b' → Child b}
    (h : ∀ i, τ (σ i) = i) : ∀ x y, σ x = σ y → x = y :=
  fun x y e => by rw [← h x, e, h]

/-- The alphabet-permutation isomorphism of presented algebras. -/
def presPermIso {b' : TreeN} (σ : Child b → Child b') (τ : Child b' → Child b) (h1 : ∀ i, τ (σ i) = i)
    (h2 : ∀ i, σ (τ i) = i) : PresAlgIso b b' :=
  ⟨mapQ σ (inj_of_left_inv h1), mapQ τ (inj_of_left_inv h2),
    fun x => evalPresented_injective (by
      rw [evalPresented_mapQ, evalPresented_mapQ, PrefixPartial.mapPP_comp_id σ τ h1]),
    fun y => evalPresented_injective (by
      rw [evalPresented_mapQ, evalPresented_mapQ, PrefixPartial.mapPP_comp_id τ σ h2]),
    fun x y => by
      induction x using ind
      induction y using ind
      rfl⟩

/-- **Automorphism classification**: every automorphism of the presented algebra is the
alphabet-permutation isomorphism of a bijection of the generator alphabet. -/
theorem presented_automorphism_classification (ψ : PresAlgIso b b) :
    ∃ (σ τ : Child b → Child b) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ i, σ (τ i) = i),
      ∀ x, ψ.fwd x = (presPermIso σ τ h1 h2).fwd x := by
  obtain ⟨σ, τ, h1, h2, h⟩ := PrefixPartial.automorphism_classification ψ.toPIso
  refine ⟨σ, τ, h1, h2, fun x => evalPresented_injective ?_⟩
  rw [← PresAlgIso.toPIso_fwd, h (evalPresented x)]
  exact (evalPresented_mapQ σ (inj_of_left_inv h1) x).symm

/-- **Marked versus unmarked**: every isomorphism of the unmarked algebras carries the marked
generator family onto the marked generator family, along a bijection of the alphabets. -/
theorem iso_moves_generators {b' : TreeN} (ψ : PresAlgIso b b') (c : Child b) :
    ψ.fwd (fwdQ c) = fwdQ (PrefixPartial.childMap ψ.toPIso c) ∧
    ψ.fwd (bwdQ c) = bwdQ (PrefixPartial.childMap ψ.toPIso c) := by
  constructor
  · apply evalPresented_injective
    rw [← PresAlgIso.toPIso_fwd, PrefixPartial.iso_eq_mapPP]
    rfl
  · apply evalPresented_injective
    rw [← PresAlgIso.toPIso_fwd, PrefixPartial.iso_eq_mapPP]
    rfl

/-! ## §18. Intrinsic length of full-domain elements -/

/-- **The length** of a full-domain element. -/
def lenQ (x : FDQ b) : TreeN := Word.depth (qWord x)

/-- **L1** (intrinsic characterization, hence well-definedness): the length is the number of
parent steps from the algebraic root. -/
theorem lenQ_intrinsic (x : FDQ b) (n : TreeN) : RootedRel.Anc ParentQS oneFDQ x n ↔ n = lenQ x := by
  have h := presTree_depth (qWord x) n
  rw [wordQ_qWord] at h
  exact h

theorem lenQ_one : lenQ (oneFDQ : FDQ b) = TreeN.zero := rfl

theorem lenQ_irred {x : FDQ b} (h : IsIrredQ x.val) : lenQ x = TreeN.one := by
  obtain ⟨c, hc⟩ := (isIrredQ_iff _).mp h
  have hx : x = wordQ [c] := FDQ.ext (by rw [hc]; exact (fwdWordQ_single c).symm)
  rw [hx]
  show Word.depth (qWord (wordQ [c])) = TreeN.one
  rw [qWord_wordQ]
  rfl

/-- **L2**: additivity. -/
theorem lenQ_mul (x y : FDQ b) : lenQ (mulFDQ x y) = lenQ x + lenQ y := by
  show Word.depth (qWord (mulFDQ x y)) = _
  rw [qWord_mulFDQ, WordAlg.depth_appL]
  rfl

theorem wordQ_cons (c : Child b) (u : Word (Child b)) : wordQ (c :: u) = mulFDQ (wordQ [c]) (wordQ u) :=
  FDQ.ext (by
    show fwdWordQ (c :: u) = mulQ (fwdWordQ [c]) (fwdWordQ u)
    rw [fwdWordQ_single]
    rfl)

/-- **Uniqueness of the length**: every map that is `0` at the root, `1` on irreducibles and
additive is `lenQ`. -/
theorem lenQ_unique (ℓ : FDQ b → TreeN) (h0 : ℓ oneFDQ = TreeN.zero)
    (h1 : ∀ x : FDQ b, IsIrredQ x.val → ℓ x = TreeN.one) (hm : ∀ x y, ℓ (mulFDQ x y) = ℓ x + ℓ y)
    (x : FDQ b) : ℓ x = lenQ x := by
  rw [← wordQ_qWord x]
  generalize qWord x = u
  induction u with
  | nil => exact h0
  | cons c u ih =>
    rw [wordQ_cons, hm, ih, lenQ_mul,
      h1 (wordQ [c]) ((isIrredQ_iff _).mpr ⟨c, fwdWordQ_single c⟩),
      lenQ_irred (x := wordQ [c]) ((isIrredQ_iff _).mpr ⟨c, fwdWordQ_single c⟩)]

/-- **L3**: the length is invariant under every isomorphism of presented algebras. -/
theorem lenQ_iso {b' : TreeN} (ψ : PresAlgIso b b') (x : FDQ b) :
    ∃ h : FullDomainQ (ψ.fwd x.val), lenQ ⟨ψ.fwd x.val, h⟩ = lenQ x := by
  have hx := qWord_spec x
  have key : evalPresented (ψ.fwd x.val) =
      PrefixPartial.pair (mapL (PrefixPartial.childMap ψ.toPIso) (qWord x)) [] := by
    rw [← PresAlgIso.toPIso_fwd, hx, evalPresented_fwdWordQ, PrefixPartial.iso_fwd_fd]
  have hfd : FullDomainQ (ψ.fwd x.val) :=
    (fullDomainQ_iff _).mpr ⟨_, (eq_fwdWordQ_iff _ _).mpr key⟩
  refine ⟨hfd, ?_⟩
  show Word.depth (PrefixPartial.leftWord (evalPresented (ψ.fwd x.val))) = Word.depth (qWord x)
  rw [key]
  exact WordAlg.depth_mapL _ _

/-- **L4**: agreement with `Word.depth` under the reconstruction. -/
theorem lenQ_wordQ (u : Word (Child b)) : lenQ (wordQ u) = Word.depth u := by
  show Word.depth (qWord (wordQ u)) = _
  rw [qWord_wordQ]

/-- The word `c^n`. -/
def powWord (c : Child b) : TreeN → Word (Child b)
  | [] => []
  | _ :: n => c :: powWord c n

theorem depth_powWord (c : Child b) : (n : TreeN) → Word.depth (powWord c n) = n
  | [] => rfl
  | a :: n => by
    show succ (Word.depth (powWord c n)) = a :: n
    rw [depth_powWord c n]
    cases a
    rfl

/-- **Every `TreeN` length is attained** as soon as there is a generator (`b ≥ 1`). -/
theorem lenQ_attained (c : Child b) (n : TreeN) : ∃ x : FDQ b, lenQ x = n :=
  ⟨wordQ (powWord c n), by rw [lenQ_wordQ, depth_powWord]⟩

/-- **`b = 0`**: the full-domain monoid is the identity alone, of length zero. -/
theorem arity_zero_fd (x : FDQ TreeN.zero) : x = oneFDQ ∧ lenQ x = TreeN.zero := by
  have h : qWord x = [] := WordAlg.empty_alphabet_word (fun c => Child.zero_empty c) _
  have hx : x = oneFDQ := by rw [← wordQ_qWord x, h]; rfl
  exact ⟨hx, by rw [hx]; rfl⟩

theorem unary_word_eq_of_depth : (u v : Word (Child TreeN.one)) → Word.depth u = Word.depth v → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: u, c :: v, h => by
    have e : Word.depth u = Word.depth v := by
      injection h
    rw [Child.one_unique a, Child.one_unique c, unary_word_eq_of_depth u v e]

/-- **`b = 1`**: the length is an isomorphism of the full-domain monoid onto `(TreeN, +, zero)`:
bijective, additive and zero at the root. -/
theorem unary_length_iso :
    (∀ x y : FDQ TreeN.one, lenQ x = lenQ y → x = y) ∧ (∀ n : TreeN, ∃ x : FDQ TreeN.one, lenQ x = n) ∧
    (∀ x y : FDQ TreeN.one, lenQ (mulFDQ x y) = lenQ x + lenQ y) ∧ lenQ (oneFDQ : FDQ TreeN.one) = TreeN.zero := by
  refine ⟨fun x y h => ?_, lenQ_attained (Child.first (TreeN.zero_lt_succ TreeN.zero)), lenQ_mul, rfl⟩
  rw [← wordQ_qWord x, ← wordQ_qWord y, unary_word_eq_of_depth _ _ h]

end PresentedPrefix

end LocalStar

end
