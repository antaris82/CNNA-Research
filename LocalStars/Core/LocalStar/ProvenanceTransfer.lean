module

public import LocalStar.ProvenanceData

@[expose] public section

/-!
# Task 17 — Part IV (items 16–17) and Part IX (items 35–36). Provenance under alphabet
relabelling; no equivariant address from a numeric value

Relabellings are **injective** alphabet maps `f : α → β` acting on admissible triples by
`NumPre.mapA f hf` (letterwise `mapL f`).  Injectivity is needed for the action: a non-injective
map merges distinct addresses (Task 16 `NumPre.mapL_merges`).

**Item 35 — provenance transport.**  `mapProv f hf : ProvQ α → ProvQ β` transports the source.
* source: `(mapProv f hf p).source = mapA f hf p.source` — addresses are **transported**, not
  preserved literally (they live in different types) (`source_mapProv`);
* canonical fraction: **preserved** (`canon_mapProv`), so
  `canon ∘ mapProv = canonQ ∘ transfer ∘ forget` (`canon_square`);
* value: `forget ∘ mapProv = transfer ∘ forget` (`forget_mapProv`, needs `TwoLetters β` because
  `transfer` does);
* `mapProv` is injective (`mapProv_injective`) and functorial (`mapProv_comp`, `mapProv_id`).

**Item 17 — no equivariant address.**  Source: `TreeQ α`; target: `TriplePath α`; action: an
injective alphabet self-map `σ` acting on triples by `mapA σ` and on `TreeQ α` trivially — the
induced action on values is the identity (`mk_mapA_self`, no `TwoLetters` needed).  If `σ` has
**no fixed letter**, no triple is `σ`-fixed (`no_fixed_triple`) and hence **no map
`s : TreeQ α → TriplePath α` is σ-equivariant** (`no_equivariant_map`), in particular no
equivariant section of `TreeQ.mk` exists (`no_equivariant_section`).  This is a symmetry
obstruction, not an inference from non-injectivity: a non-equivariant constructive section does
exist under `TwoLetters α` (`Prov.sectionQ`), and different letter pairs give different sections
(`sections_differ`), so sections are not unique.
-/

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace Prov

open Info NumPre NumRep RatNF WordAlg

variable {α β γ : Type}

/-! ## Provenance transport -/

/-- Transport of provenance-aware data along an injective relabelling. -/
def mapProv (f : α → β) (hf : Function.Injective f) (p : ProvQ α) : ProvQ β :=
  ofTriple (mapA f hf p.source)

theorem source_mapProv (f : α → β) (hf : Function.Injective f) (p : ProvQ α) :
    (mapProv f hf p).source = mapA f hf p.source := rfl

/-- **The canonical fraction is preserved.** -/
theorem canon_mapProv (f : α → β) (hf : Function.Injective f) (p : ProvQ α) :
    canon (mapProv f hf p) = canon p := by
  rw [canon_eq_nf, canon_eq_nf, source_mapProv, toFrac_mapA]

/-- **The value square**: `forget ∘ mapProv = transfer ∘ forget`. -/
theorem forget_mapProv [TwoLetters β] (f : α → β) (hf : Function.Injective f) (p : ProvQ α) :
    forget (mapProv f hf p) = TreeQ.transfer α β (forget p) := by
  rw [forget_eq_mk p]
  exact mk_mapA f hf p.source

/-- **The numeric square**: transport then canonical value equals value, transfer, canonical
value. -/
theorem canon_square [TwoLetters β] (f : α → β) (hf : Function.Injective f) (p : ProvQ α) :
    canon (mapProv f hf p) = canonQ (TreeQ.transfer α β (forget p)) := by
  rw [canon_mapProv, canonQ_transfer]
  rfl

theorem mapL_comp (f : α → β) (g : β → γ) (w : Word α) : mapL g (mapL f w) = mapL (fun a => g (f a)) w :=
  WordAlg.mapL_comp_word f g w

theorem mapL_id (w : Word α) : mapL (fun a => a) w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show a :: mapL (fun a => a) w = a :: w
    rw [ih]

theorem mapA_comp (f : α → β) (hf : Function.Injective f) (g : β → γ) (hg : Function.Injective g)
    (t : TriplePath α) :
    mapA g hg (mapA f hf t) = mapA (fun a => g (f a)) (fun _ _ e => hf (hg e)) t :=
  triple_ext (mapL_comp f g t.p1) (mapL_comp f g t.p2) (mapL_comp f g t.p3)

theorem mapA_id (t : TriplePath α) : mapA (fun a => a) (fun _ _ e => e) t = t :=
  triple_ext (mapL_id t.p1) (mapL_id t.p2) (mapL_id t.p3)

theorem mapProv_comp (f : α → β) (hf : Function.Injective f) (g : β → γ)
    (hg : Function.Injective g) (p : ProvQ α) :
    mapProv g hg (mapProv f hf p) = mapProv (fun a => g (f a)) (fun _ _ e => hf (hg e)) p :=
  (ext_iff_source _ _).mpr (mapA_comp f hf g hg p.source)

theorem mapProv_id (p : ProvQ α) : mapProv (fun a => a) (fun _ _ e => e) p = p :=
  (ext_iff_source _ _).mpr
    ((source_mapProv (fun a : α => a) (fun _ _ e => e) p).trans (mapA_id p.source))

theorem mapA_injective (f : α → β) (hf : Function.Injective f) :
    Function.Injective (mapA f hf) := fun _ _ e =>
  triple_ext (mapL_injective hf (congrArg TriplePath.p1 e))
    (mapL_injective hf (congrArg TriplePath.p2 e)) (mapL_injective hf (congrArg TriplePath.p3 e))

/-- **Transport is injective**: no provenance is lost along an injective relabelling. -/
theorem mapProv_injective (f : α → β) (hf : Function.Injective f) :
    Function.Injective (mapProv f hf) := fun p q e =>
  (ext_iff_source p q).mpr (mapA_injective f hf (congrArg ProvQ.source e))

/-! ## Item 17: no equivariant address assignment -/

/-- The induced action of a relabelling on rational values is trivial. -/
theorem mk_mapA_self (σ : α → α) (hσ : Function.Injective σ) (t : TriplePath α) :
    TreeQ.mk (mapA σ hσ t) = TreeQ.mk t :=
  TreeQ.sound (rel_of_toFrac_eq (toFrac_mapA σ hσ t))

/-- A word fixed by a fixed-point-free relabelling is the root. -/
theorem mapL_fixed_nil (σ : α → α) (hfree : ∀ a, σ a ≠ a) : ∀ w : Word α, mapL σ w = w → w = []
  | [], _ => rfl
  | a :: _, h => (hfree a (List.cons.inj h).1).elim

/-- **No admissible triple is fixed by a fixed-point-free relabelling.** -/
theorem no_fixed_triple (σ : α → α) (hσ : Function.Injective σ) (hfree : ∀ a, σ a ≠ a)
    (t : TriplePath α) : mapA σ hσ t ≠ t := fun e =>
  t.ne12 ((mapL_fixed_nil σ hfree t.p1 (congrArg TriplePath.p1 e)).trans
    (mapL_fixed_nil σ hfree t.p2 (congrArg TriplePath.p2 e)).symm)

/-- **No equivariant address map.**  Since the action on values is trivial, equivariance of
`s : TreeQ α → TriplePath α` means `s x = mapA σ (s x)`; this is impossible at every value. -/
theorem no_equivariant_map (σ : α → α) (hσ : Function.Injective σ) (hfree : ∀ a, σ a ≠ a)
    (s : TreeQ α → TriplePath α) (hs : ∀ x, s (x) = mapA σ hσ (s x)) (x : TreeQ α) : False :=
  no_fixed_triple σ hσ hfree (s x) (hs x).symm

/-- In particular there is no equivariant section of `TreeQ.mk`, as soon as `TreeQ α` has an
element (the hypothesis `x₀` is needed: over the empty alphabet `TreeQ α` is empty). -/
theorem no_equivariant_section (σ : α → α) (hσ : Function.Injective σ) (hfree : ∀ a, σ a ≠ a)
    (x₀ : TreeQ α) :
    ¬ ∃ s : TreeQ α → TriplePath α, (∀ x, TreeQ.mk (s x) = x) ∧ ∀ x, s x = mapA σ hσ (s x) :=
  fun ⟨s, _, heq⟩ => no_equivariant_map σ hσ hfree s heq x₀

/-- Sections are not unique: the sections attached to the two orderings of a letter pair differ
at every value. -/
theorem sections_differ {a c : α} (h : a ≠ c) (x : TreeQ α) :
    (@sectionQ α ⟨a, c, h⟩ x).source ≠ (@sectionQ α ⟨c, a, fun e => h e.symm⟩ x).source :=
  fun e => ofFrac_depends_on_letters h (canonQ x) (congrArg TriplePath.p1 e)

end Prov
end LocalStar
end
