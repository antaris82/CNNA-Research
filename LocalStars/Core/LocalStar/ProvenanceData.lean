module

public import LocalStar.RationalNormalForm
public import LocalStar.NumberPrerequisites
public import LocalStar.FiberPairing

@[expose] public section

/-!
# Task 17 — Part II (items 4–9) and Part IX (item 33). Provenance-aware rational data

The existing carriers are reused unchanged: `TriplePath α` (primitive addresses), `Frac`
(raw fraction data), `TreeQ α := Quot TriplePath.Rel` (the rational quotient, **not replaced**),
`RatNF.nf`, `RatNF.canonQ` (canonical fraction).  The new structure

    ProvQ α := { source : TriplePath α, value : TreeQ α, consistent : value = TreeQ.mk source }

stores a primitive representative **beside** its rational value.  It introduces no arithmetic.

**The diagram (item 33).**  Every arrow is a definition:

    TriplePath α ──ofTriple──► ProvQ α ──forget──► TreeQ α ──canonQ──► Frac
         │                        │ source                ▲
         └──────── TreeQ.mk ──────┼───────────────────────┘
                                  ▼
                             TriplePath α

`provenance_diagram`: `forget ∘ ofTriple = TreeQ.mk`, `source ∘ ofTriple = id`,
`canon ∘ ofTriple = canonQ ∘ TreeQ.mk = nf ∘ toFrac`, `canon = canonQ ∘ forget`.

**Lossless control.**  `ofTriple` and `source` are mutually inverse (`ofTriple_source`,
`source_ofTriple`), so `ProvQ α` carries exactly the information of `TriplePath α`
(`ext_iff_source`).  This injectivity is trivial and is **not** a reconstruction theorem.

**Item 8 — the equality ladder** (`equality_ladder`):

    t = t'  ⇒  lens t = lens t'  ⇒  toFrac t = toFrac t'  ⇒  Rel t t'
            ⇔  TreeQ.mk t = TreeQ.mk t'  ⇔  canonQ (mk t) = canonQ (mk t')

The first three implications are **not reversible** whenever two distinct letters exist
(`NumPre.toFrac_chain`, reused).  Equality of canonical fractions is equivalent to equality of
rational values, never to equality of primitive addresses (`canon_eq_not_source_eq`).

**Item 9 — fibers of `forget`.**  `forget p = forget q ↔ Rel p.source q.source ↔ canon p = canon q`
(`forget_fiber`, `forget_fiber_canon`).  `forget` is surjective (`forget_surjective`, a
proposition proved by quotient induction — no section is extracted), its fiber quotient is
in bijection with `TreeQ α` (`fiberQ_forget_bijective`), and it is not injective for two
letters (`forget_collision`).  Under `TwoLetters α` there **is** an explicit constructive section
`sectionQ x := ofTriple (ofFrac (canonQ x))` (`forget_sectionQ`); it is not a left inverse
(`sectionQ_not_leftInv`) and it depends on the designated ordered letter pair
(`NumPre.ofFrac_depends_on_letters`).

**Item 34 — refinement.**  The canonical fraction adds nothing to the value
(`canon_adds_nothing`); the primitive source strictly refines it (`source_strictly_refines`).
-/

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace Prov

open Info NumPre NumRep RatNF

variable {α β : Type}

/-! ## Primitive triples: extensionality -/

/-- Admissible triples are determined by their three addresses (the remaining fields are
proofs). -/
theorem triple_ext {t t' : TriplePath α} (h1 : t.p1 = t'.p1) (h2 : t.p2 = t'.p2)
    (h3 : t.p3 = t'.p3) : t = t' := by
  cases t
  cases t'
  cases h1
  cases h2
  cases h3
  rfl

/-- The address triple of an admissible triple. -/
def addrs (t : TriplePath α) : Word α × Word α × Word α := (t.p1, t.p2, t.p3)

theorem addrs_injective : Function.Injective (addrs (α := α)) := fun _ _ e =>
  triple_ext (congrArg Prod.fst e) (congrArg (fun x => x.2.1) e) (congrArg (fun x => x.2.2) e)

/-! ## The provenance-aware representation -/

/-- A primitive triple together with the rational value it determines. -/
structure ProvQ (α : Type) where
  source : TriplePath α
  value : TreeQ α
  consistent : value = TreeQ.mk source

/-- Construction from a primitive triple. -/
def ofTriple (t : TriplePath α) : ProvQ α := ⟨t, TreeQ.mk t, rfl⟩

/-- Forgetting the provenance. -/
def forget (p : ProvQ α) : TreeQ α := p.value

/-- The canonical fraction of the value. -/
def canon (p : ProvQ α) : Frac := canonQ p.value

theorem forget_ofTriple (t : TriplePath α) : forget (ofTriple t) = TreeQ.mk t := rfl

theorem source_ofTriple (t : TriplePath α) : (ofTriple t).source = t := rfl

theorem forget_eq_mk (p : ProvQ α) : forget p = TreeQ.mk p.source := p.consistent

/-- `ofTriple` inverts `source`. -/
theorem ofTriple_source (p : ProvQ α) : ofTriple p.source = p := by
  cases p with
  | mk s v c =>
    cases c
    rfl

/-- **Equality of provenance-aware data is equality of the primitive sources.** -/
theorem ext_iff_source (p q : ProvQ α) : p = q ↔ p.source = q.source :=
  ⟨fun h => congrArg ProvQ.source h, fun h => by rw [← ofTriple_source p, ← ofTriple_source q, h]⟩

theorem ofTriple_injective : Function.Injective (ofTriple (α := α)) := fun _ _ e =>
  congrArg ProvQ.source e

theorem source_injective : Function.Injective (ProvQ.source (α := α)) := fun p q e =>
  (ext_iff_source p q).mpr e

theorem canon_eq_canonQ_forget (p : ProvQ α) : canon p = canonQ (forget p) := rfl

theorem canon_eq_nf (p : ProvQ α) : canon p = nf (toFrac p.source) := by
  show canonQ p.value = _
  rw [p.consistent]
  rfl

/-- **The provenance diagram commutes.** -/
theorem provenance_diagram (t : TriplePath α) :
    forget (ofTriple t) = TreeQ.mk t ∧ (ofTriple t).source = t ∧
    canon (ofTriple t) = canonQ (TreeQ.mk t) ∧ canonQ (TreeQ.mk t) = nf (toFrac t) ∧
    canon (ofTriple t) = canonQ (forget (ofTriple t)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Item 8: the equality ladder -/

theorem rel_of_toFrac_eq {t t' : TriplePath α} (h : toFrac t = toFrac t') : Rel t t' := by
  rw [rel_iff_eqv]
  exact Frac.eqv_of_eq h

theorem mk_eq_iff_rel (t t' : TriplePath α) : TreeQ.mk t = TreeQ.mk t' ↔ Rel t t' :=
  ⟨TreeQ.exact, TreeQ.sound⟩

/-- Equal canonical fractions iff related triples. -/
theorem canonQ_mk_eq_iff (t t' : TriplePath α) :
    canonQ (TreeQ.mk t) = canonQ (TreeQ.mk t') ↔ Rel t t' :=
  nf_eq_iff _ _

/-- **The equality ladder** for primitive triples. -/
theorem equality_ladder (t t' : TriplePath α) :
    (t = t' → lens t = lens t') ∧ (lens t = lens t' → toFrac t = toFrac t') ∧
    (toFrac t = toFrac t' → Rel t t') ∧ (Rel t t' ↔ TreeQ.mk t = TreeQ.mk t') ∧
    (TreeQ.mk t = TreeQ.mk t' ↔ canonQ (TreeQ.mk t) = canonQ (TreeQ.mk t')) :=
  ⟨fun h => by rw [h], fun h => toFrac_of_lens h, rel_of_toFrac_eq,
   (mk_eq_iff_rel t t').symm, ⟨fun h => by rw [h], fun h => canonQ_injective h⟩⟩

/-- Equal canonical fractions do not imply equal addresses (two distinct letters). -/
theorem canon_eq_not_source_eq {a c : α} (h : a ≠ c) :
    ∃ t t' : TriplePath α, canonQ (TreeQ.mk t) = canonQ (TreeQ.mk t') ∧ t.p1 ≠ t'.p1 :=
  ⟨tA h, tB h, (canonQ_mk_eq_iff _ _).mpr (rel_of_toFrac_eq (toFrac_collision h).same),
    (toFrac_collision h).differ⟩

/-! ## Item 9: fibers of the forgetful map -/

theorem forget_fiber (p q : ProvQ α) : FiberEq forget p q ↔ Rel p.source q.source := by
  show forget p = forget q ↔ _
  rw [forget_eq_mk, forget_eq_mk]
  exact mk_eq_iff_rel _ _

theorem forget_fiber_canon (p q : ProvQ α) : FiberEq forget p q ↔ canon p = canon q :=
  ⟨fun h => congrArg canonQ h, fun h => canonQ_injective h⟩

theorem forget_fiber_nf (p q : ProvQ α) :
    FiberEq forget p q ↔ nf (toFrac p.source) = nf (toFrac q.source) := by
  rw [forget_fiber_canon, canon_eq_nf, canon_eq_nf]

/-- Equal sources give equal values (the source refines the value). -/
theorem source_refines_forget {p q : ProvQ α} (h : p.source = q.source) : FiberEq forget p q := by
  rw [(ext_iff_source p q).mpr h]
  rfl

/-- `forget` is surjective (proved by quotient induction; no section is extracted). -/
theorem forget_surjective (x : TreeQ α) : ∃ p : ProvQ α, forget p = x := by
  induction x using TreeQ.ind_mk with
  | h t => exact ⟨ofTriple t, rfl⟩

/-- The fiber quotient of `forget` is in bijection with the rational quotient. -/
theorem fiberQ_forget_bijective :
    Function.Injective (FiberQ.toY (forget (α := α))) ∧
    ∀ x : TreeQ α, ∃ q : FiberQ (forget (α := α)), FiberQ.toY forget q = x :=
  ⟨FiberQ.toY_injective forget, fun x => (FiberQ.toY_image forget x).mpr (forget_surjective x)⟩

section Letters

variable [TwoLetters α]

/-- `forget` loses the primitive source (two letters): same value, different source. -/
def forget_collision : Collision (forget (α := α)) ProvQ.source :=
  ⟨ofTriple tOne, ofTriple tTwo, frac_mk_collision.same, fun e =>
    frac_mk_collision.differ (congrArg toFrac e)⟩

theorem forget_not_injective : ¬ Function.Injective (forget (α := α)) :=
  forget_collision.not_injective

/-- **An explicit constructive section** of `TreeQ.mk` (two designated letters). -/
def sectionQ (x : TreeQ α) : ProvQ α := ofTriple (ofFrac (canonQ x))

theorem mk_ofFrac_canonQ (x : TreeQ α) : TreeQ.mk (ofFrac (canonQ x)) = x := ofF_canonQ x

theorem forget_sectionQ (x : TreeQ α) : forget (sectionQ x) = x := ofF_canonQ x

/-- The section is a right inverse but not a left inverse of `forget`. -/
theorem sectionQ_not_leftInv : ¬ ∀ p : ProvQ α, sectionQ (forget p) = p := fun h =>
  forget_not_injective (injective_of_leftInv h)

/-- The value of the section is the canonical fraction. -/
theorem canon_sectionQ (x : TreeQ α) : canon (sectionQ x) = canonQ x := by
  show canonQ (forget (sectionQ x)) = canonQ x
  rw [forget_sectionQ]

end Letters

/-! ## Item 34: refinement by the added observables -/

/-- The canonical fraction adds no information to the value: identical fiber relations. -/
theorem canon_adds_nothing (p q : ProvQ α) :
    FiberEq (pairMap forget canon) p q ↔ FiberEq forget p q :=
  (pair_same_iff_factors forget canon).mpr (fun _ _ e => congrArg canonQ e) p q

/-- Adding the value to the source adds nothing either. -/
theorem value_adds_nothing_to_source (p q : ProvQ α) :
    FiberEq (pairMap ProvQ.source forget) p q ↔ FiberEq ProvQ.source p q :=
  (pair_same_iff_factors _ forget).mpr (fun _ _ e => source_refines_forget e) p q

/-- **The source strictly refines the value** (two letters): an explicit pair identified by the
value and separated by `(value, source)`. -/
theorem source_strictly_refines [TwoLetters α] :
    ∃ p q : ProvQ α, FiberEq forget p q ∧ ¬ FiberEq (pairMap forget ProvQ.source) p q :=
  ⟨_, _, strict_of_collision forget_collision⟩

end Prov
end LocalStar
end
