module

public import LocalStar.RationalNormalForm
public import LocalStar.NumberRepresentations

@[expose] public section

/-!
# Task 17 — Parts I and IV (items 2, 3, 14, 15). Exact alphabet domains of the rational
constructions

Correction of the construction atlas.  For an alphabet `α`:

| construction | Lean | assumption actually used |
|---|---|---|
| A. quotient type `TreeQ α := Quot TriplePath.Rel` | Foundation `TreeQ` | none |
| B. quotient constructor `TreeQ.mk` | Foundation `TreeQ.mk` | none |
| C. canonical fraction `canonQ : TreeQ α → Frac` | `RatNF.canonQ` | none |
| D. operations and `instTField` | Foundation, `section Ops` | `[TwoLetters α]` |
| E. realization `ofFrac`, `ofF` of arbitrary fractions | Foundation | `[TwoLetters α]` |
| F. `transfer α β`, `arityIso` | Foundation | `[TwoLetters β]` resp. both |

**What is proved about these assumptions here (and nothing more):**
* **Realization (E).**  If every fraction is realized by an admissible triple, the letters are not
  all equal (`realization_not_allEqual`, no decidability needed); for alphabets with decidable
  equality, realization of every fraction holds **iff** there are two distinct letters
  (`realization_iff_two_letters`).  This is a necessity theorem for E, not for D.
* **Empty alphabet.**  There is no admissible triple (`triple_empty`), `TreeQ α` has no element
  (`treeQ_empty`), there is **no field structure of any kind** on `TreeQ α` (`no_field_empty`), and
  there is no `TwoLetters α` (`no_twoLetters_empty`).  So for the field structure, nonemptiness of
  `α` is a proved necessary condition — the only necessity result proved in this module.
* **One-letter alphabet `UnitChild`.**  `TreeQ UnitChild` is inhabited (`unary_inhabited`) but no
  admissible triple has rational value zero (`unary_canon_ne_zero`, from Task 15
  `unary_numer_ne_zero`); `TwoLetters UnitChild` is impossible (Task 15 `unary_not_twoLetters`), so
  the existing field instance is **not available** — an interface fact.  Whether `TreeQ UnitChild`
  admits some other field structure is **not** decided here (no impossibility claim).
* **Two letters.**  The existing operations, field instance data, realization class `ofF` and
  `transfer` do **not depend on which ordered pair** of letters is designated
  (`ofF_letters_indep`, `addQ_letters_indep`, `mulQ_letters_indep`, `negQ_letters_indep`,
  `invQ_letters_indep`, `zeroQ_letters_indep`, `oneQ_letters_indep`, `transfer_letters_indep`): an
  ordered pair is needed for the implementation, but its choice is invisible in `TreeQ α`.  Only
  the primitive witness `ofFrac` depends on the chosen pair (Task 16
  `NumPre.ofFrac_depends_on_letters`).
-/

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace Alph

open RatNF NumRep

variable {α β : Type}

/-! ## Empty alphabet -/

theorem word_empty (hα : α → False) : ∀ w : Word α, w = []
  | [] => rfl
  | a :: _ => (hα a).elim

/-- **No admissible triple over the empty alphabet.** -/
theorem triple_empty (hα : α → False) (t : TriplePath α) : False :=
  t.ne12 ((word_empty hα t.p1).trans (word_empty hα t.p2).symm)

/-- **`TreeQ α` is empty over the empty alphabet.** -/
theorem treeQ_empty (hα : α → False) (x : TreeQ α) : False := by
  induction x using TreeQ.ind_mk with
  | h t => exact triple_empty hα t

/-- **No field structure whatsoever** exists on `TreeQ α` over the empty alphabet. -/
theorem no_field_empty (hα : α → False) (F : TField (TreeQ α)) : False :=
  treeQ_empty hα (@CSR.zero _ F.toCSR)

theorem no_twoLetters_empty (hα : α → False) (h : TwoLetters α) : False := hα h.l0

/-! ## One-letter alphabet -/

/-- An admissible triple over the one-letter alphabet. -/
def unaryTriple : TriplePath UnitChild :=
  ⟨[], [UnitChild.only, UnitChild.only], [UnitChild.only], fun e => (nomatch e),
    fun e => (nomatch e), fun e => (nomatch (List.cons.inj e).2), TreeN.lt_succ_self TreeN.one⟩

theorem unary_inhabited : ∃ x : TreeQ UnitChild, x = TreeQ.mk unaryTriple := ⟨_, rfl⟩

/-- **Zero is not a rational value over the one-letter alphabet.** -/
theorem unary_canon_ne_zero (x : TreeQ UnitChild) : canonQ x ≠ Frac.zero := by
  induction x using TreeQ.ind_mk with
  | h t =>
    intro e
    have h1 : Frac.Eqv (toFrac t) Frac.zero := by
      have h2 := nf_eqv (toFrac t)
      rw [← canonQ_mk, e] at h2
      exact Frac.eqv_symm h2
    exact unary_numer_ne_zero t (Frac.num_eq_zero_of_eqv_zero h1)

/-! ## Realization of all fractions: exact alphabet condition -/

/-- Over an alphabet whose letters are all equal, words are determined by their depth. -/
theorem word_eq_of_allEqual (hα : ∀ a c : α, a = c) :
    ∀ u v : Word α, Word.depth u = Word.depth v → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: u, c :: v, h => by
    rw [hα a c, word_eq_of_allEqual hα u v (TreeN.succ_injective h)]

/-- Over such an alphabet no admissible triple has numerator zero. -/
theorem numer_ne_zero_of_allEqual (hα : ∀ a c : α, a = c) (t : TriplePath α) : numer t ≠ 𝟘 :=
  fun e => t.ne12 (word_eq_of_allEqual hα _ _ (by
    rw [← pathSum_eq_depth, ← pathSum_eq_depth]
    exact mkZ_eq_zero e))

/-- **Necessity**: if every fraction is realized by an admissible triple, the letters of `α` are
not all equal. -/
theorem realization_not_allEqual (h : ∀ f : Frac, ∃ t : TriplePath α, Frac.Eqv (toFrac t) f) :
    ¬ ∀ a c : α, a = c := fun hα => by
  obtain ⟨t, ht⟩ := h Frac.zero
  exact numer_ne_zero_of_allEqual hα t (Frac.num_eq_zero_of_eqv_zero ht)

/-- With decidable letter equality, two distinct words of equal depth exhibit two distinct letters. -/
theorem exists_ne_of_words [DecidableEq α] :
    ∀ u v : Word α, u ≠ v → Word.depth u = Word.depth v → ∃ a c : α, a ≠ c
  | [], [], h, _ => (h rfl).elim
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | a :: u, c :: v, hne, h =>
    if e : a = c then
      exists_ne_of_words u v (fun e' => hne (by rw [e, e'])) (TreeN.succ_injective h)
    else ⟨a, c, e⟩

/-- **Exact condition for realizing every fraction** (decidable alphabets): every fraction is the
fraction datum of some admissible triple iff `α` has two distinct letters. -/
theorem realization_iff_two_letters [DecidableEq α] :
    (∀ f : Frac, ∃ t : TriplePath α, Frac.Eqv (toFrac t) f) ↔ ∃ a c : α, a ≠ c := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h Frac.zero
    have e : pathSum t.p1 = pathSum t.p2 := mkZ_eq_zero (Frac.num_eq_zero_of_eqv_zero ht)
    exact exists_ne_of_words t.p1 t.p2 t.ne12 (by rw [← pathSum_eq_depth, ← pathSum_eq_depth]; exact e)
  · intro ⟨a, c, hac⟩ f
    refine ⟨@ofFrac α ⟨a, c, hac⟩ f, ?_⟩
    rw [@toFrac_ofFrac α ⟨a, c, hac⟩]
    exact Frac.eqv_refl f

/-! ## Two letters: independence of the designated ordered pair -/

section Indep

variable (I J : TwoLetters α)

theorem ofF_letters_indep (f : Frac) : @TreeQ.ofF α I f = @TreeQ.ofF α J f := by
  apply TreeQ.sound
  show Frac.Eqv (toFrac (@ofFrac α I f)) (toFrac (@ofFrac α J f))
  rw [@toFrac_ofFrac α I, @toFrac_ofFrac α J]
  exact Frac.eqv_refl f

theorem zeroQ_letters_indep : @TreeQ.zeroQ α I = @TreeQ.zeroQ α J := ofF_letters_indep I J _

theorem oneQ_letters_indep : @TreeQ.oneQ α I = @TreeQ.oneQ α J := ofF_letters_indep I J _

theorem addQ_letters_indep (x y : TreeQ α) : @TreeQ.addQ α I x y = @TreeQ.addQ α J x y := by
  induction x using TreeQ.ind_mk with
  | h t =>
    induction y using TreeQ.ind_mk with
    | h s => exact ofF_letters_indep I J _

theorem mulQ_letters_indep (x y : TreeQ α) : @TreeQ.mulQ α I x y = @TreeQ.mulQ α J x y := by
  induction x using TreeQ.ind_mk with
  | h t =>
    induction y using TreeQ.ind_mk with
    | h s => exact ofF_letters_indep I J _

theorem negQ_letters_indep (x : TreeQ α) : @TreeQ.negQ α I x = @TreeQ.negQ α J x := by
  induction x using TreeQ.ind_mk with
  | h t => exact ofF_letters_indep I J _

theorem invQ_letters_indep (x : TreeQ α) : @TreeQ.invQ α I x = @TreeQ.invQ α J x := by
  induction x using TreeQ.ind_mk with
  | h t => exact ofF_letters_indep I J _

theorem transfer_letters_indep (I' J' : TwoLetters β) (x : TreeQ α) :
    @TreeQ.transfer α β I' x = @TreeQ.transfer α β J' x := by
  induction x using TreeQ.ind_mk with
  | h t => exact ofF_letters_indep I' J' _

end Indep

end Alph
end LocalStar
end
