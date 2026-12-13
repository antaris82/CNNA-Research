module

public import LocalStar.PathInformation

@[expose] public section

/-!
# Task 16 — Parts I and III. Primitive prerequisites of the word algebra

Everything here is stated for the Foundation carriers `Word α := List α`, `TreeN := UnaryPath`
(`UnaryPath := List UnitChild`) and the Foundation map `Word.pathSum`; nothing is rebuilt.

**F01 — `TreeN` versus `pathSum` (corrected dependency).**  `TreeN` is *defined* as the unary
path carrier (`treeN_def`, `unary_eq_word`); it is introduced before, and independently of, the
general map `Word.pathSum : Word α → TreeN`, which needs `TreeN` as its codomain.  On the unary
alphabet `pathSum` is the identity (`pathSum_unary_id`), so it is not the construction of `TreeN`.

**F04 — universal property.**  `pathSum` is the *unique* monoid homomorphism
`(Word α, appL, []) → (TreeN, +, zero)` sending every one-letter word to `one`
(`pathSum_isHom`, `pathSum_eq_lift`, `pathSum_universal`, from `WordAlg.lift_unique`).  Neither
hypothesis can be dropped inside the class of maps `Word α → TreeN` (for alphabets with a letter; over
the empty alphabet the generator condition is vacuous — Task 17 `AddrRec.pathSum_universal_empty`):
the doubled path length is a
homomorphism with the wrong generator value (`double_isHom`, `double_ne_pathSum`), and the
"nonempty indicator" has the right generator values but is not a homomorphism
(`nonempty_generator_value`, `nonempty_ne_pathSum`).  `pathSum` is invariant under every alphabet
map (`pathSum_mapL`).

**F03 — what the abstract monoid determines.**  The generators are intrinsic to the monoid: they
are exactly its atoms (`isAtom_iff`), the unit is the unique idempotent-like neutral element
(`unit_unique`), and the parent relation is "left multiplication by an atom" (`isParent_iff_atom`).
Hence the **unlabelled** rooted tree is reconstructed from the monoid alone.  The **labels** are
not: an alphabet involution induces a monoid automorphism (`mapL_hom_invol`) preserving atoms and
the parent relation (`mapL_isAtom`, `mapL_isParent`) while moving a designated generator
(`relabel_moves_generator`).  So the labelled tree needs the designated generator embedding
`a ↦ [a]` as additional data.

**F05 — address reconstruction from path length plus supplementary data.**  With `takeT k w` the
`k` most recently applied letters (stored head-first):
* sufficient on the class `depth ≤ k`: `reconstruct_le`;
* insufficient on depth `k+1` for every alphabet with two distinct letters: `positions_insufficient`;
* necessity of every position: any observable that does not separate a single-letter change at
  one position fails (`position_necessary`);
* named cases: last applied label (`headLabel`) sufficient on depth `≤ one`
  (`head_reconstruct_one`) and insufficient at depth two (`head_insufficient`); first (root-edge)
  label insufficient at depth two (`rootLabel_insufficient`); first and last label together
  insufficient at depth three (`head_root_insufficient`).
These are statements on explicitly specified word classes, not absolute minimality claims.
-/

open TreeN ListOps Word

namespace LocalStar
namespace WordPre

open Info WordAlg

variable {α β : Type}

/-! ## F01: the definitional dependency of `TreeN` -/

/-- `TreeN` is by definition the unary path carrier. -/
theorem treeN_def : TreeN = UnaryPath := rfl

/-- The unary path carrier is the word carrier over the one-letter alphabet (both are lists). -/
theorem unary_eq_word : UnaryPath = Word UnitChild := rfl

/-- On the unary alphabet the general path-length map is the identity. -/
theorem pathSum_unary_id (n : TreeN) : pathSum (α := UnitChild) n = n := UnaryTree.pathSum_self n

/-! ## F04: the universal property of `pathSum` -/

/-- The additive monoid of `TreeN`. -/
def treeNMonoid : MonoidData TreeN :=
  ⟨fun m n => m + n, TreeN.zero, TreeN.add_assoc, TreeN.zero_add, TreeN.add_zero⟩

theorem pathSum_isHom : IsHom (wordMonoid α) treeNMonoid pathSum :=
  ⟨rfl, PathInfo.pathSum_appL⟩

/-- `pathSum` is the free-monoid extension of the constant generator value `one`. -/
theorem pathSum_eq_lift (w : Word α) : pathSum w = lift treeNMonoid (fun _ => TreeN.one) w :=
  lift_unique treeNMonoid _ pathSum pathSum_isHom (fun _ => rfl) w

/-- **Uniqueness**: every homomorphism sending each generator to `one` is `pathSum`. -/
theorem pathSum_universal (f : Word α → TreeN) (hf : IsHom (wordMonoid α) treeNMonoid f)
    (h1 : ∀ a, f [a] = TreeN.one) (w : Word α) : f w = pathSum w := by
  rw [lift_unique treeNMonoid _ f hf h1, pathSum_eq_lift]

/-- The doubled path length. -/
def double (w : Word α) : TreeN := pathSum w + pathSum w

theorem double_isHom : IsHom (wordMonoid α) treeNMonoid (double (α := α)) := by
  refine ⟨rfl, fun u v => ?_⟩
  show pathSum (appL u v) + pathSum (appL u v) = (pathSum u + pathSum u) + (pathSum v + pathSum v)
  rw [PathInfo.pathSum_appL, TreeN.add_assoc, TreeN.add_assoc, TreeN.add_left_comm (pathSum v)]

/-- The generator condition is needed: a homomorphism with generator value `two` differs. -/
theorem double_ne_pathSum (a : α) : double [a] ≠ pathSum [a] := fun h =>
  nomatch (TreeN.succ_injective h)

/-- The "nonempty indicator". -/
def nonemptyInd : Word α → TreeN
  | [] => TreeN.zero
  | _ :: _ => TreeN.one

theorem nonempty_generator_value (a : α) : nonemptyInd [a] = TreeN.one := rfl

/-- The homomorphism condition is needed: correct generator values, different map. -/
theorem nonempty_ne_pathSum (a : α) : nonemptyInd [a, a] ≠ pathSum [a, a] := fun h =>
  nomatch (TreeN.succ_injective h)

theorem nonempty_not_hom (a : α) : ¬ IsHom (wordMonoid α) treeNMonoid (nonemptyInd (α := α)) :=
  fun h => nonempty_ne_pathSum a (pathSum_universal _ h (fun _ => rfl) [a, a])

/-- **Relabelling invariance**: path length ignores the labels. -/
theorem pathSum_mapL (f : α → β) (w : Word α) : pathSum (mapL f w) = pathSum w := by
  rw [pathSum_eq_depth, pathSum_eq_depth, depth_mapL]

/-! ## F03: generators, unit and parent relation from the monoid -/

/-- Atoms of the word monoid: non-unit elements admitting only trivial factorizations. -/
def IsAtom (w : Word α) : Prop := w ≠ [] ∧ ∀ u v, appL u v = w → u = [] ∨ v = []

theorem appL_eq_nil_right {u v : Word α} (h : appL u v = []) : v = [] :=
  (WordAlg.appL_eq_nil_both h).2

theorem isAtom_single (a : α) : IsAtom [a] := by
  show [a] ≠ [] ∧ ∀ u v, appL u v = [a] → u = [] ∨ v = []
  refine ⟨fun h => (nomatch h), fun u v h => ?_⟩
  cases u with
  | nil => exact Or.inl rfl
  | cons x u =>
    injection h with _ h2
    exact Or.inr (appL_eq_nil_right h2)

/-- **Generators are intrinsic**: the atoms of the word monoid are exactly the one-letter words. -/
theorem isAtom_iff (w : Word α) : IsAtom w ↔ ∃ a, w = [a] := by
  constructor
  · intro ⟨hne, hfac⟩
    cases w with
    | nil => exact absurd rfl hne
    | cons a r =>
      cases r with
      | nil => exact ⟨a, rfl⟩
      | cons x r' =>
        rcases hfac [a] (x :: r') rfl with h | h
        · exact nomatch h
        · exact nomatch h
  · intro ⟨a, ha⟩
    rw [ha]
    exact isAtom_single a

/-- The unit is intrinsic: an element acting trivially on one word is the unit. -/
theorem unit_unique {e w : Word α} (h : appL e w = w) : e = [] := appL_eq_self h

/-- **The parent relation is left multiplication by an atom.** -/
theorem isParent_iff_atom (p v : Word α) : IsParent p v ↔ ∃ g, IsAtom g ∧ v = appL g p := by
  constructor
  · intro ⟨c, hc⟩
    exact ⟨[c], isAtom_single c, hc⟩
  · intro ⟨g, hg, hv⟩
    obtain ⟨c, rfl⟩ := (isAtom_iff g).mp hg
    exact ⟨c, hv⟩

/-- An alphabet involution induces an involutive monoid automorphism of the words. -/
theorem mapL_hom_invol (σ : α → α) (hσ : ∀ a, σ (σ a) = a) :
    IsHom (wordMonoid α) (wordMonoid α) (mapL σ) ∧ ∀ w, mapL σ (mapL σ w) = w := by
  refine ⟨mapL_isHom σ, fun w => ?_⟩
  induction w with
  | nil => rfl
  | cons a w ih =>
    show σ (σ a) :: mapL σ (mapL σ w) = a :: w
    rw [hσ, ih]

/-- Alphabet maps send atoms to atoms. -/
theorem mapL_isAtom (f : α → β) {w : Word α} (h : IsAtom w) : IsAtom (mapL f w) := by
  obtain ⟨a, rfl⟩ := (isAtom_iff w).mp h
  exact isAtom_single (f a)

/-- Alphabet maps preserve the (unlabelled) parent relation. -/
theorem mapL_isParent (f : α → β) {p v : Word α} (h : IsParent p v) :
    IsParent (mapL f p) (mapL f v) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨f c, rfl⟩

/-- **Labels are additional data**: a relabelling automorphism moves a designated generator. -/
theorem relabel_moves_generator (σ : α → α) {a c : α} (h : σ a = c) (hac : a ≠ c) :
    mapL σ [a] ≠ [a] := fun e => by
  injection e with e1 _
  exact hac (e1.symm.trans h)

/-! ## F05: path length plus positional data -/

/-- The `k` most recently applied letters (the first `k` stored entries). -/
def takeT : TreeN → Word α → Word α
  | [], _ => []
  | _ :: _, [] => []
  | _ :: k, a :: w => a :: takeT k w

theorem takeT_of_le : ∀ {k : TreeN} {w : Word α}, PathLE (depth w) k → takeT k w = w
  | [], [], _ => rfl
  | _ :: _, [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: k, a :: w, h => by
    cases h with
    | succ_le _ _ h' =>
      show a :: takeT k w = a :: w
      rw [takeT_of_le h']

theorem depth_eq_of_pathSum {u v : Word α} (h : pathSum u = pathSum v) : depth u = depth v := by
  rw [← pathSum_eq_depth, ← pathSum_eq_depth]
  exact h

/-- **Sufficiency on `depth ≤ k`**: path length and the `k` most recent letters determine the
word.  (Task17Final note: on this class `takeT k u = u` already (`takeT_of_le`), so the
path-length hypothesis is not needed for the conclusion when both words lie in the class.) -/
theorem reconstruct_le (k : TreeN) {u v : Word α} (hu : PathLE (depth u) k)
    (h1 : pathSum u = pathSum v) (h2 : takeT k u = takeT k v) : u = v := by
  have hv : PathLE (depth v) k := by
    rw [← depth_eq_of_pathSum h1]
    exact hu
  rw [← takeT_of_le hu, ← takeT_of_le hv]
  exact h2

theorem takeT_appL_rep (a : α) : ∀ (k : TreeN) (s : Word α), takeT k (appL (rep a k) s) = rep a k
  | [], _ => rfl
  | _ :: k, s => by
    show a :: takeT k (appL (rep a k) s) = a :: rep a k
    rw [takeT_appL_rep a k s]

theorem pathSum_appL_single (p : Word α) (a c : α) : pathSum (appL p [a]) = pathSum (appL p [c]) := by
  rw [PathInfo.pathSum_appL, PathInfo.pathSum_appL]
  rfl

theorem appL_single_ne (p : Word α) {a c : α} (hac : a ≠ c) : appL p [a] ≠ appL p [c] := fun e =>
  hac (by
    have e' := appL_left_cancel e
    exact (List.cons.inj e').1)

/-- **Insufficiency at depth `k+1`**: two different words with the same length and the same `k`
most recent letters. -/
theorem positions_insufficient (k : TreeN) {a c : α} (hac : a ≠ c) :
    pathSum (appL (rep a k) [a]) = pathSum (appL (rep a k) [c]) ∧
    takeT k (appL (rep a k) [a]) = takeT k (appL (rep a k) [c]) ∧
    appL (rep a k) [a] ≠ appL (rep a k) [c] ∧
    depth (appL (rep a k) [a]) = succ k := by
  refine ⟨pathSum_appL_single _ a c, ?_, appL_single_ne _ hac, ?_⟩
  · rw [takeT_appL_rep, takeT_appL_rep]
  · rw [← pathSum_eq_depth, PathInfo.pathSum_appL, pathSum_rep]
    exact TreeN.add_one k

/-- The collision behind `positions_insufficient`, for the observable `takeT k`. -/
def positions_collision (k : TreeN) {a c : α} (hac : a ≠ c) :
    Collision (pairMap pathSum (takeT k)) (fun w : Word α => w) :=
  ⟨appL (rep a k) [a], appL (rep a k) [c],
    by
      obtain ⟨h1, h2, _, _⟩ := positions_insufficient k hac
      show (pathSum _, takeT k _) = (pathSum _, takeT k _)
      rw [h1, h2],
    (positions_insufficient k hac).2.2.1⟩

/-- **Necessity of every position**: changing one letter at an arbitrary position keeps the path
length; an observable that does not separate the two words cannot reconstruct the address. -/
theorem position_necessary (p s : Word α) {a c : α} (hac : a ≠ c) (E : Word α → β)
    (hE : E (appL p (a :: s)) = E (appL p (c :: s))) :
    ¬ Function.Injective (pairMap pathSum E) := by
  intro hinj
  have hps : pathSum (appL p (a :: s)) = pathSum (appL p (c :: s)) := by
    rw [PathInfo.pathSum_appL, PathInfo.pathSum_appL, pathSum_cons, pathSum_cons]
  have e := hinj (show pairMap pathSum E (appL p (a :: s)) = pairMap pathSum E (appL p (c :: s)) by
    show (pathSum _, E _) = (pathSum _, E _)
    rw [hps, hE])
  have e' := appL_left_cancel e
  injection e' with e1 _
  exact hac e1

/-- The letter of the root edge (the first step from the root); `d` for the root. -/
def rootLabel (d : α) : Word α → α
  | [] => d
  | [a] => a
  | _ :: x :: w => rootLabel d (x :: w)

theorem not_le_two_one (n : TreeN) : ¬ PathLE (succ (succ n)) TreeN.one := fun h => by
  cases h with
  | succ_le _ _ h' => exact nomatch h'

/-- The last applied label is sufficient on words of depth at most one. -/
theorem head_reconstruct_one (d : α) {u v : Word α} (hu : PathLE (depth u) TreeN.one)
    (h1 : pathSum u = pathSum v) (h2 : PathInfo.headLabel d u = PathInfo.headLabel d v) : u = v := by
  have hv : PathLE (depth v) TreeN.one := by
    rw [← depth_eq_of_pathSum h1]
    exact hu
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => exact absurd (depth_eq_of_pathSum h1) (fun e => nomatch e)
  | cons a u =>
    cases v with
    | nil => exact absurd (depth_eq_of_pathSum h1) (fun e => nomatch e)
    | cons c v =>
      cases u with
      | cons x u => exact absurd hu (not_le_two_one (depth u))
      | nil =>
        cases v with
        | cons y v => exact absurd hv (not_le_two_one (depth v))
        | nil =>
          have e : a = c := h2
          rw [e]

/-- The last applied label is insufficient at depth two. -/
theorem head_insufficient (d : α) {a c : α} (hac : a ≠ c) :
    pathSum [a, a] = pathSum [a, c] ∧ PathInfo.headLabel d [a, a] = PathInfo.headLabel d [a, c] ∧
    ([a, a] : Word α) ≠ [a, c] :=
  ⟨rfl, rfl, fun e => by injection e with _ e2; injection e2 with e3 _; exact hac e3⟩

/-- The root-edge label is insufficient at depth two. -/
theorem rootLabel_insufficient (d : α) {a c : α} (hac : a ≠ c) :
    pathSum [a, a] = pathSum [c, a] ∧ rootLabel d [a, a] = rootLabel d [c, a] ∧
    ([a, a] : Word α) ≠ [c, a] :=
  ⟨rfl, rfl, fun e => by injection e with e1 _; exact hac e1⟩

/-- Last and root-edge labels together are insufficient at depth three. -/
theorem head_root_insufficient (d : α) {a c : α} (hac : a ≠ c) :
    pathSum [a, a, a] = pathSum [a, c, a] ∧
    PathInfo.headLabel d [a, a, a] = PathInfo.headLabel d [a, c, a] ∧
    rootLabel d [a, a, a] = rootLabel d [a, c, a] ∧ ([a, a, a] : Word α) ≠ [a, c, a] :=
  ⟨rfl, rfl, rfl, fun e => by injection e with _ e2; injection e2 with e3 _; exact hac e3⟩

end WordPre
end LocalStar
end
