module

public import LocalStar.WordPrerequisites

@[expose] public section

/-!
# Task 17 — Part I (item 3) and Part V (items 18–20). Alphabet-size qualifications of the
`pathSum` theory; further address-reconstruction observables

**Item 3 — empty, one-letter and larger alphabets.**  The universal property
`WordPre.pathSum_universal` holds for **every** alphabet, including the empty one.  The necessity
witnesses differ:
* the homomorphism condition is necessary for **every** alphabet, including the empty one: the
  constant map `constOne` satisfies the generator condition vacuously or literally and is not
  `pathSum` (`constOne_generator`, `constOne_ne_pathSum`); Task 16 `nonempty_ne_pathSum` needs a
  letter `a : α`;
* the generator condition is **not** necessary for the empty alphabet: there, the homomorphism
  condition alone characterizes `pathSum` (`pathSum_universal_empty`; e.g. `double = pathSum`,
  `double_eq_pathSum_empty`); for an alphabet with a letter it is necessary (Task 16
  `double_ne_pathSum (a : α)`);
* over the empty alphabet `pathSum` is not surjective (`pathSum_not_surjective_empty`); Task 15
  `pathSum_surjective` assumes a letter `a : α`;
* `pathSum` is injective iff all letters are equal (Task 15 `pathSum_injective_iff`), in particular
  for the empty and the one-letter alphabet.

**Items 19–20 — reconstruction observables** (domain stated in each theorem):
* last label and parent together reconstruct every nonempty word (`head_parent_reconstruct`), and
  with path length every word (`pathSum_head_parent_injective`) — unrestricted depth;
* parent alone with path length fails (siblings, `parent_insufficient`);
* the **root-side prefix** of depth `k` (`rootPrefix k`) is sufficient on `depth ≤ k`
  (`rootPrefix_reconstruct`) and insufficient at depth `k + 1` (`rootPrefix_insufficient`);
* **symmetry collision principle**: an observable invariant under a relabelling `σ` cannot
  reconstruct any word moved by `σ`, even together with path length (`symmetry_collision`).
No encoding-minimality theorem is claimed (OPEN unless an encoding class is specified).
-/

open TreeN ListOps Word

namespace LocalStar
namespace AddrRec

open Info WordAlg WordPre PathInfo

variable {α β : Type}

/-! ## Item 3: alphabet-size qualifications -/

/-- The constant map with value `one`. -/
def constOne : Word α → TreeN := fun _ => TreeN.one

theorem constOne_generator (a : α) : constOne [a] = TreeN.one := rfl

/-- The homomorphism condition is necessary for every alphabet (no letter needed). -/
theorem constOne_ne_pathSum : constOne (α := α) [] ≠ pathSum (α := α) [] := fun e => nomatch e

theorem constOne_not_hom : ¬ IsHom (wordMonoid α) treeNMonoid (constOne (α := α)) :=
  fun h => nomatch h.1

theorem word_nil_of_empty (hα : α → False) : ∀ w : Word α, w = []
  | [] => rfl
  | a :: _ => (hα a).elim

/-- **Empty alphabet**: the homomorphism condition alone characterizes `pathSum`. -/
theorem pathSum_universal_empty (hα : α → False) (f : Word α → TreeN)
    (hf : IsHom (wordMonoid α) treeNMonoid f) (w : Word α) : f w = pathSum w := by
  rw [word_nil_of_empty hα w]
  exact hf.1

/-- Over the empty alphabet the doubled length equals `pathSum`: the generator condition is not
necessary there. -/
theorem double_eq_pathSum_empty (hα : α → False) (w : Word α) : double w = pathSum w :=
  pathSum_universal_empty hα double double_isHom w

/-- Over the empty alphabet `pathSum` is not surjective. -/
theorem pathSum_not_surjective_empty (hα : α → False) : ¬ ∃ w : Word α, pathSum w = TreeN.one :=
  fun ⟨w, hw⟩ => by
    rw [word_nil_of_empty hα w] at hw
    exact nomatch hw

/-! ## Last label and parent -/

/-- The parent word (the root is its own parent here). -/
def parentW : Word α → Word α
  | [] => []
  | _ :: p => p

/-- **Last label and parent reconstruct every nonempty word.** -/
theorem head_parent_reconstruct (d : α) {u v : Word α} (hu : u ≠ []) (hv : v ≠ [])
    (h1 : headLabel d u = headLabel d v) (h2 : parentW u = parentW v) : u = v := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a p =>
    cases v with
    | nil => exact absurd rfl hv
    | cons c q =>
      have e1 : a = c := h1
      have e2 : p = q := h2
      rw [e1, e2]

/-- With path length: the triple `(pathSum, last label, parent)` is injective on all words. -/
theorem pathSum_head_parent_injective (d : α) :
    Function.Injective (pairMap pathSum (fun w : Word α => (headLabel d w, parentW w))) := by
  intro u v e
  have e0 : pathSum u = pathSum v := congrArg Prod.fst e
  have e1 : headLabel d u = headLabel d v := congrArg (fun x => x.2.1) e
  have e2 : parentW u = parentW v := congrArg (fun x => x.2.2) e
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => exact absurd (depth_eq_of_pathSum e0) (fun h => nomatch h)
  | cons a p =>
    cases v with
    | nil => exact absurd (depth_eq_of_pathSum e0) (fun h => nomatch h)
    | cons c q =>
      exact head_parent_reconstruct d (fun h => nomatch h) (fun h => nomatch h) e1 e2

/-- Path length and parent alone fail (two siblings). -/
theorem parent_insufficient {a c : α} (h : a ≠ c) :
    pathSum [a] = pathSum [c] ∧ parentW [a] = parentW [c] ∧ ([a] : Word α) ≠ [c] :=
  ⟨rfl, rfl, fun e => h (List.cons.inj e).1⟩

/-! ## Root-side prefixes -/

/-- The root-side prefix of depth `k`: the ancestor at depth `min k (depth w)`. -/
def rootPrefix (k : TreeN) : Word α → Word α
  | [] => []
  | a :: p => if PathLE (depth (a :: p)) k then a :: p else rootPrefix k p

theorem rootPrefix_of_le (k : TreeN) : ∀ {w : Word α}, PathLE (depth w) k → rootPrefix k w = w
  | [], _ => rfl
  | a :: p, h => by
    show (if PathLE (depth (a :: p)) k then a :: p else rootPrefix k p) = a :: p
    rw [ite_eq_left h]

/-- **Sufficiency on `depth ≤ k`.** -/
theorem rootPrefix_reconstruct (k : TreeN) {u v : Word α} (hu : PathLE (depth u) k)
    (h1 : pathSum u = pathSum v) (h2 : rootPrefix k u = rootPrefix k v) : u = v := by
  have hv : PathLE (depth v) k := by
    rw [← depth_eq_of_pathSum h1]
    exact hu
  rw [← rootPrefix_of_le k hu, ← rootPrefix_of_le k hv]
  exact h2

theorem depth_rep' (x : α) (n : TreeN) : depth (rep x n) = n := by
  rw [← pathSum_eq_depth, pathSum_rep]

theorem rootPrefix_cons_rep (k : TreeN) (x a : α) :
    rootPrefix k (x :: rep a k) = rep a k := by
  show (if PathLE (depth (x :: rep a k)) k then x :: rep a k else rootPrefix k (rep a k)) = rep a k
  have hn : ¬ PathLE (depth (x :: rep a k)) k := by
    show ¬ PathLE (succ (depth (rep a k))) k
    rw [depth_rep']
    exact TreeN.not_lt_of_le (TreeN.le_refl k) ∘ TreeN.lt_of_succ_le
  rw [ite_eq_right hn, rootPrefix_of_le k (by rw [depth_rep']; exact TreeN.le_refl k)]

/-- **Insufficiency at depth `k + 1`**: two words differing in the most recent letter. -/
theorem rootPrefix_insufficient (k : TreeN) {a c : α} (h : a ≠ c) :
    pathSum (a :: rep a k) = pathSum (c :: rep a k) ∧
    rootPrefix k (a :: rep a k) = rootPrefix k (c :: rep a k) ∧
    (a :: rep a k : Word α) ≠ c :: rep a k ∧ depth (a :: rep a k) = succ k := by
  refine ⟨by rw [pathSum_cons, pathSum_cons], by rw [rootPrefix_cons_rep, rootPrefix_cons_rep],
    fun e => h (List.cons.inj e).1, ?_⟩
  show succ (depth (rep a k)) = succ k
  rw [depth_rep']

/-! ## Symmetry collision principle -/

/-- **An observable invariant under a relabelling `σ` cannot reconstruct a word moved by `σ`**,
even together with path length. -/
def symmetry_collision (σ : α → α) (E : Word α → β) (hE : ∀ w, E (mapL σ w) = E w)
    {w : Word α} (hw : mapL σ w ≠ w) : Collision (pairMap pathSum E) (fun u : Word α => u) :=
  ⟨mapL σ w, w, by
    show (pathSum (mapL σ w), E (mapL σ w)) = (pathSum w, E w)
    rw [pathSum_mapL, hE], hw⟩

end AddrRec
end LocalStar
end
