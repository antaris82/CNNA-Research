module

public import LocalStar.NumberRepresentations
public import LocalStar.WordPrerequisites

@[expose] public section

/-!
# Task 16 — Part IV. Numerical representations: fibers, representatives, naturality

Reuses the Foundation carriers `TreeN`, `TreeZ` (normalized pairs), `Frac`, `TriplePath α`,
`TreeQ α := Quot TriplePath.Rel` and the Task 15 module `NumberRepresentations`.

**N02 — exact fibers of `TriplePath.toFrac`.**  `toFrac t = toFrac t'` iff the numerators and the
denominators agree (`toFrac_fiber`), iff the path-length pairs `(|P1|, |P2|)` are `PairEq` and the
gaps agree (`toFrac_fiber_lengths`).  `toFrac` factors through the length triple
`lens t = (|P1|, |P2|, |P3|)` (`toFrac_factors_lens`).  It is **not injective** whenever the
alphabet has two distinct letters: two admissible triples with different addresses and the same
length triple (`addr_collision`, `toFrac_not_injective`).  The chain
`TriplePath → lens → Frac → TreeQ` loses information at every step, each witnessed by an explicit
collision (`lens_collision`: same fraction data, different lengths; `frac_mk_collision`: same
rational, different fraction data).  These three maps have different fibers.

**Representatives.**  The fraction data have the explicit triple representative
`canonTriple t := ofFrac (toFrac t)`: it is a normal form for the `toFrac` fibers
(`canonTriple_toFrac`, `canonTriple_idem`, `canonTriple_eq_iff`), but it depends on the designated
letters of the `TwoLetters` instance: exchanging the two letters changes it
(`ofFrac_depends_on_letters`).  It is canonical relative to the designated letters only.

**N05 — naturality under alphabet relabelling.**  An *injective* alphabet map acts on admissible
triples (`mapA`), preserves the length triple and the fraction data (`lens_mapA`, `toFrac_mapA`)
and the square `mk ∘ mapA = transfer ∘ mk` commutes (`mk_mapA`).  Injectivity is required for this
action: a non-injective map identifies distinct addresses (`mapL_merges`).

**N01 — `TreeZ` normalization.**  Reused: `normPair` is idempotent (`NumRep.normPair_idem`),
related to its input (`NumRep.normPair_rel`), unique (`TreeN.normal_unique`); new: the normal form
of a raw pair is a complete invariant of its class (`mkZP_eq_iff_rel`), negation of raw pairs is the
swap (`mkZP_swap`), and addition of raw pairs commutes with normalization (`repZ_add`).  All of
these hold without hypotheses on the raw pair.
-/

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace NumPre

open Info WordAlg NumRep

/-! ## N01: integer normal forms -/

/-- The normalized pair is a complete invariant of the raw-pair class. -/
theorem mkZP_eq_iff_rel (p q : TreeN × TreeN) : mkZP p = mkZP q ↔ PairRel p q :=
  ⟨fun h => mkZ_exact h, fun h => mkZ_sound h⟩

/-- Negation of raw pairs is the swap. -/
theorem mkZP_swap (p : TreeN × TreeN) : mkZP (p.2, p.1) = -mkZP p := (neg_mk p.1 p.2).symm

/-- Normalization commutes with componentwise addition of raw pairs. -/
theorem repZ_add (p q : TreeN × TreeN) :
    repZ (mkZP p + mkZP q) = normPair (p.1 + q.1) (p.2 + q.2) := by
  rw [mkZP_add]
  rfl

section Fibers

variable {α : Type}

/-! ## N02: fibers of `toFrac` -/

/-- **Exact fibers of `toFrac`.** -/
theorem toFrac_fiber (t t' : TriplePath α) :
    toFrac t = toFrac t' ↔ numer t = numer t' ∧ denom t = denom t' :=
  ⟨fun h => ⟨congrArg Frac.num h, congrArg Frac.den h⟩, fun h => Frac.ext h.1 h.2⟩

/-- The same fibers in terms of path lengths. -/
theorem toFrac_fiber_lengths (t t' : TriplePath α) :
    toFrac t = toFrac t' ↔
      PairEq (pathSum t.p1) (pathSum t.p2) (pathSum t'.p1) (pathSum t'.p2) ∧ denom t = denom t' := by
  rw [toFrac_fiber]
  exact ⟨fun h => ⟨mkZ_exact h.1, h.2⟩, fun h => ⟨mkZ_sound h.1, h.2⟩⟩

/-- The length triple of a triple path. -/
def lens (t : TriplePath α) : TreeN × TreeN × TreeN := (pathSum t.p1, pathSum t.p2, pathSum t.p3)

/-- `toFrac` depends on a triple only through its path lengths (across alphabets). -/
theorem toFrac_of_lens {β : Type} {t : TriplePath α} {t' : TriplePath β} (h : lens t = lens t') :
    toFrac t = toFrac t' := by
  have e1 : pathSum t.p1 = pathSum t'.p1 := congrArg Prod.fst h
  have e2 : pathSum t.p2 = pathSum t'.p2 := congrArg (fun x => x.2.1) h
  have e3 : pathSum t.p3 = pathSum t'.p3 := congrArg (fun x => x.2.2) h
  apply Frac.ext
  · show mkZ (pathSum t.p1) (pathSum t.p2) = mkZ (pathSum t'.p1) (pathSum t'.p2)
    rw [e1, e2]
  · show diff (pathSum t.p3) (pathSum t.p2) = diff (pathSum t'.p3) (pathSum t'.p2)
    rw [e2, e3]

theorem toFrac_factors_lens : Factors (lens (α := α)) toFrac := fun _ _ h => toFrac_of_lens h

/-- Admissible triples with explicit addresses (two distinct letters `a ≠ c`). -/
def tA {a c : α} (h : a ≠ c) : TriplePath α :=
  ⟨[a, a, a], [c, c], [a],
    fun e => h (List.cons.inj e).1,
    fun e => (nomatch (List.cons.inj e).2),
    fun e => h (List.cons.inj e).1.symm,
    TreeN.lt_succ_self TreeN.one⟩

def tB {a c : α} (h : a ≠ c) : TriplePath α :=
  ⟨[c, a, a], [c, c], [a],
    fun e => h (List.cons.inj (List.cons.inj e).2).1,
    fun e => h (List.cons.inj e).1.symm,
    fun e => h (List.cons.inj e).1.symm,
    TreeN.lt_succ_self TreeN.one⟩

def tC {a c : α} (h : a ≠ c) : TriplePath α :=
  ⟨[a, a, a, a], [c, c, c], [a, a],
    fun e => h (List.cons.inj e).1,
    fun e => (nomatch (List.cons.inj (List.cons.inj e).2).2),
    fun e => h (List.cons.inj e).1.symm,
    TreeN.lt_succ_self TreeN.two⟩

/-- **Address loss**: same length triple, different first address. -/
def addr_collision {a c : α} (h : a ≠ c) : Collision (lens (α := α)) (fun t => t.p1) :=
  ⟨tA h, tB h, rfl, fun e => h (List.cons.inj e).1⟩

/-- `toFrac` collision as a `Collision` record. -/
def toFrac_collision {a c : α} (h : a ≠ c) : Collision (toFrac (α := α)) (fun t => t.p1) :=
  ⟨tA h, tB h, toFrac_factors_lens _ _ rfl, fun e => h (List.cons.inj e).1⟩

/-- **`toFrac` is not injective** (two letters). -/
theorem toFrac_not_injective {a c : α} (h : a ≠ c) : ¬ Function.Injective (toFrac (α := α)) :=
  (toFrac_collision h).not_injective

theorem denom_tA {a c : α} (h : a ≠ c) : denom (tA h) = TreeN.one :=
  (denom_unique (tA h) (D := TreeN.one) rfl).symm

theorem denom_tC {a c : α} (h : a ≠ c) : denom (tC h) = TreeN.one :=
  (denom_unique (tC h) (D := TreeN.one) rfl).symm

/-- **Length loss**: same fraction data, different length triples. -/
def lens_collision {a c : α} (h : a ≠ c) : Collision (toFrac (α := α)) lens :=
  ⟨tA h, tC h, Frac.ext (mkZ_sound rfl) ((denom_tA h).trans (denom_tC h).symm),
    fun e => nomatch congrArg Prod.fst e⟩

end Fibers

section Letters

variable {α : Type} [TwoLetters α]

/-- **Fraction-data loss**: the same rational, different fraction data (`1/1` versus `2/2`). -/
def frac_mk_collision : Collision (TreeQ.mk (α := α)) toFrac :=
  ⟨tOne, tTwo, TreeQ.sound tOne_tTwo_rel, fun e => by
    have e' : denom (tOne (α := α)) = denom (tTwo (α := α)) := congrArg Frac.den e
    have hd1 : denom (tOne (α := α)) = TreeN.one := by
      unfold tOne
      exact witness_denom TreeN.one TreeN.zero TreeN.one (zero_lt_succ TreeN.zero)
    have hd2 : denom (tTwo (α := α)) = TreeN.two := by
      unfold tTwo
      exact witness_denom TreeN.two TreeN.zero TreeN.two (zero_lt_succ TreeN.one)
    rw [hd1, hd2] at e'
    exact nomatch e'⟩

/-- `TreeQ.mk` factors through `toFrac`. -/
theorem mk_factors_toFrac : Factors (toFrac (α := α)) TreeQ.mk := fun t t' e => by
  rw [mk_eq_ofF_toFrac, mk_eq_ofF_toFrac, e]

/-- **The chain `TriplePath → lens → Frac → TreeQ`**: each map factors through the previous one,
and each step loses information (explicit collisions). -/
theorem toFrac_chain : Factors (lens (α := α)) toFrac ∧ Factors (toFrac (α := α)) TreeQ.mk ∧
    (∃ t t' : TriplePath α, lens t = lens t' ∧ t ≠ t') ∧
    (∃ t t' : TriplePath α, toFrac t = toFrac t' ∧ lens t ≠ lens t') ∧
    (∃ t t' : TriplePath α, TreeQ.mk t = TreeQ.mk t' ∧ toFrac t ≠ toFrac t') :=
  ⟨toFrac_factors_lens, mk_factors_toFrac,
    ⟨_, _, (addr_collision TwoLetters.ne).same, (addr_collision TwoLetters.ne).distinct⟩,
    ⟨_, _, (lens_collision TwoLetters.ne).same, (lens_collision TwoLetters.ne).differ⟩,
    ⟨_, _, frac_mk_collision.same, frac_mk_collision.differ⟩⟩

/-! ## Representatives of the fraction data -/

/-- The explicit triple representative of the fraction data of `t`. -/
def canonTriple (t : TriplePath α) : TriplePath α := ofFrac (toFrac t)

theorem canonTriple_toFrac (t : TriplePath α) : toFrac (canonTriple t) = toFrac t := toFrac_ofFrac _

theorem canonTriple_idem (t : TriplePath α) : canonTriple (canonTriple t) = canonTriple t := by
  unfold canonTriple
  rw [toFrac_ofFrac]

/-- `canonTriple` is a normal form for the fibers of `toFrac`. -/
theorem canonTriple_eq_iff (t t' : TriplePath α) : canonTriple t = canonTriple t' ↔ toFrac t = toFrac t' :=
  ⟨fun h => by rw [← canonTriple_toFrac t, ← canonTriple_toFrac t', h],
   fun h => by unfold canonTriple; rw [h]⟩

end Letters

/-- **The representative depends on the designated letters**: exchanging the two letters of the
`TwoLetters` datum changes the first address of every witness triple. -/
theorem ofFrac_depends_on_letters {α : Type} {a c : α} (h : a ≠ c) (f : Frac) :
    (@ofFrac α ⟨a, c, h⟩ f).p1 ≠ (@ofFrac α ⟨c, a, fun e => h e.symm⟩ f).p1 := by
  intro e
  have e1 := @wP1_eq α ⟨a, c, h⟩ f.num.pos f.den
  have e2 := @wP1_eq α ⟨c, a, fun e => h e.symm⟩ f.num.pos f.den
  have e3 : (@wP1 α ⟨a, c, h⟩ f.num.pos f.den) = (@wP1 α ⟨c, a, fun e => h e.symm⟩ f.num.pos f.den) := e
  rw [e1, e2] at e3
  exact h (List.cons.inj e3).1

/-! ## N05: naturality under injective alphabet maps -/

section Natural

variable {α β : Type}

/-- The action of an injective alphabet map on admissible triples. -/
def mapA (f : α → β) (hf : Function.Injective f) (t : TriplePath α) : TriplePath β :=
  ⟨mapL f t.p1, mapL f t.p2, mapL f t.p3,
    fun e => t.ne12 (mapL_injective hf e), fun e => t.ne13 (mapL_injective hf e),
    fun e => t.ne23 (mapL_injective hf e),
    by rw [WordPre.pathSum_mapL, WordPre.pathSum_mapL]; exact t.gt⟩

theorem lens_mapA (f : α → β) (hf : Function.Injective f) (t : TriplePath α) :
    lens (mapA f hf t) = lens t := by
  show (pathSum (mapL f t.p1), pathSum (mapL f t.p2), pathSum (mapL f t.p3)) = lens t
  rw [WordPre.pathSum_mapL, WordPre.pathSum_mapL, WordPre.pathSum_mapL]
  rfl

/-- **`toFrac` is invariant under injective relabelling.** -/
theorem toFrac_mapA (f : α → β) (hf : Function.Injective f) (t : TriplePath α) :
    toFrac (mapA f hf t) = toFrac t :=
  toFrac_of_lens (lens_mapA f hf t)

/-- **Naturality square** `mk ∘ mapA = transfer ∘ mk`. -/
theorem mk_mapA [TwoLetters β] (f : α → β) (hf : Function.Injective f) (t : TriplePath α) :
    TreeQ.mk (mapA f hf t) = TreeQ.transfer α β (TreeQ.mk t) := by
  rw [TreeQ.mk_eq_ofF, toFrac_mapA]
  rfl

/-- A non-injective alphabet map identifies distinct addresses, so it does not act on admissible
triples by `mapL`. -/
theorem mapL_merges (f : α → β) {a c : α} (hac : a ≠ c) (hf : f a = f c) :
    mapL f [a] = mapL f [c] ∧ ([a] : Word α) ≠ [c] := by
  refine ⟨?_, fun e => hac (List.cons.inj e).1⟩
  show [f a] = [f c]
  rw [hf]

end Natural

end NumPre
end LocalStar
end
