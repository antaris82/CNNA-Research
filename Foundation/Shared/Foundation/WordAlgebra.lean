module

public import PrimitiveTree.RootEdges

@[expose] public section

/-!
# Task 15 — Parts III and IV. Finite word algebra and the rooted word tree

All statements use the Foundation carrier `Word α := List α` with the Foundation operations
`ListOps.appL`, `ListOps.mapL`, `Word.depth`, `Word.IsParent`, `Word.IsDesc`, `Word.Edge`,
`Word.edgeTo`, `Word.rootEdges`, `Word.DPath`.  Words store the **most recent step at the head**
(`w ⟶ c :: w`); this convention is kept throughout.

**Level 1 — global word algebra** `(Word α, appL, [])`:
* monoid laws (`appL_assoc`, `nil_appL`, `appL_nil`), additivity of depth (`depth_appL`), left and
  right cancellation (`appL_left_cancel`, `appL_right_cancel`);
* the **free-monoid universal property** for an explicit target interface `MonoidData`:
  `lift N g` is a monoid homomorphism extending `g` (`lift_isHom`, `lift_single`) and the unique
  one (`lift_unique`); every word is the product of its letters (`lift_letters`); alphabet maps
  act by the induced homomorphisms (`mapL_eq_lift`, `mapL_injective`);
* **dependence on the alphabet**: concatenation is commutative iff any two letters are equal
  (`appL_comm_iff`); in particular words over an empty alphabet are trivial
  (`empty_alphabet_word`), the unary word monoid is commutative (`unary_appL_comm`) and for two
  distinct letters `[a, c] ≠ [c, a]` (`two_letter_order`, `appL_noncomm`).  Associativity holds
  for every alphabet; noncommutativity says nothing about nonassociative products.

**Local generator actions** `gen c w = c :: w`: injective (`gen_injective`), distinct generators
give distinct results (`gen_distinct`), never fixed points (`gen_ne_self`).  The global left
action `act u w = appL u w` satisfies `act (appL u v) = act u ∘ act v` (`act_appL`), and
generator composition corresponds to concatenation **in the stored order**:
`gen c (gen d w) = act [c, d] w` (`gen_comp`) — the most recently applied generator is the head.
Every word is the result of applying its own generator sequence to the root (`act_root`), and
that sequence is unique (`act_root_injective`, `act_right_cancel`).

**Global versus local**: the children of `v` are the images of `v` under the single-letter
actions (`child_eq_act`); the child family is **not closed** under concatenation
(`children_not_closed`) — no intrinsic binary product on the children of a vertex is induced.

**Level 2 — the rooted tree** obtained from the words: parent relation = one-letter action
(`isParent_iff_act`), descendant relation = action by an arbitrary word (`isDesc_iff_act`), a
partial order (`isDesc_trans`, `isDesc_antisymm`) with least element the root (`isDesc_root`),
depth grows by one along edges (`depth_of_parent`).

**Address preservation**: an edge is determined by `(parent, symbol)` (`edge_eq_edgeTo`,
`edgeTo_injective`) and by its child endpoint (`edgeChild_injective`), whose image is exactly the
set of nonroot words (`edgeChild_image`); the directed root path determines its endpoint
(`pathEnd_rootEdges`), so `rootEdges` is injective (`rootEdges_injective`) with explicit left
inverse `pathEnd`, and two directed root paths with the same edge list end at the same vertex
(`dpath_root_endpoint`).  These are literal-address statements, not statements up to relabelling.
-/

open TreeN ListOps Word

namespace LocalStar
namespace WordAlg

variable {α β : Type}

/-! ## Monoid laws, depth, cancellation -/

theorem nil_appL (w : Word α) : appL [] w = w := rfl

theorem cons_appL (a : α) (u v : Word α) : appL (a :: u) v = a :: appL u v := rfl

theorem singleton_appL (a : α) (w : Word α) : appL [a] w = a :: w := rfl

theorem depth_appL (u v : Word α) : depth (appL u v) = depth u + depth v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show succ (depth (appL u v)) = succ (depth u) + depth v
    rw [ih]
    rfl

theorem appL_left_cancel {u v w : Word α} (h : appL u v = appL u w) : v = w := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    injection h with _ h2
    exact ih h2

/-- A proper left factor cannot leave a word unchanged. -/
theorem appL_eq_self {m q : Word α} (h : appL m q = q) : m = [] := by
  cases m with
  | nil => rfl
  | cons x m' =>
    cases q with
    | nil => exact nomatch h
    | cons a q' =>
      have h' : x :: appL m' (a :: q') = a :: q' := h
      injection h' with _ h2
      exact absurd h2 (appL_cons_ne m' a q')

theorem appL_right_cancel {u v w : Word α} (h : appL u w = appL v w) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => exact (nomatch (appL_eq_self h.symm))
  | cons a u ih =>
    cases v with
    | nil => exact (nomatch (appL_eq_self h))
    | cons b v =>
      injection h with h1 h2
      rw [h1, ih h2]

/-! ## Canonical list helpers (Task 29 narrow deduplication)

`appL_eq_nil_both`, `appL_eq_left_self_word` and `mapL_comp_word` are the single generic versions of
helpers that earlier modules had re-proved for particular alphabets; those accepted declarations
are kept (signature baseline) and now delegate to these. -/

theorem appL_eq_nil_both {s t : Word α} (h : appL s t = []) : s = [] ∧ t = [] := by
  cases s with
  | nil => exact ⟨rfl, h⟩
  | cons a s => exact nomatch h

theorem appL_eq_left_self_word {v t : Word α} (h : appL v t = v) : t = [] :=
  appL_left_cancel (h.trans (appL_nil v).symm)

theorem mapL_comp_word {γ : Type} (f : α → β) (g : β → γ) (w : Word α) :
    mapL g (mapL f w) = mapL (fun a => g (f a)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show g (f a) :: mapL g (mapL f w) = g (f a) :: mapL (fun a => g (f a)) w
    rw [ih]

/-! ## The free-monoid universal property -/

/-- An explicit target monoid interface (operation, unit, laws). -/
structure MonoidData (M : Type) where
  op : M → M → M
  unit : M
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  unit_left : ∀ a, op unit a = a
  unit_right : ∀ a, op a unit = a

/-- The word monoid. -/
def wordMonoid (α : Type) : MonoidData (Word α) :=
  ⟨appL, [], appL_assoc, fun _ => rfl, appL_nil⟩

/-- Monoid homomorphisms between two interfaces. -/
def IsHom {A B : Type} (M : MonoidData A) (N : MonoidData B) (f : A → B) : Prop :=
  f M.unit = N.unit ∧ ∀ a b, f (M.op a b) = N.op (f a) (f b)

/-- The extension of a letter assignment to all words. -/
def lift {M : Type} (N : MonoidData M) (g : α → M) : Word α → M
  | [] => N.unit
  | a :: w => N.op (g a) (lift N g w)

theorem lift_single {M : Type} (N : MonoidData M) (g : α → M) (a : α) : lift N g [a] = g a :=
  N.unit_right (g a)

theorem lift_appL {M : Type} (N : MonoidData M) (g : α → M) (u v : Word α) :
    lift N g (appL u v) = N.op (lift N g u) (lift N g v) := by
  induction u with
  | nil => exact (N.unit_left _).symm
  | cons a u ih =>
    show N.op (g a) (lift N g (appL u v)) = N.op (N.op (g a) (lift N g u)) (lift N g v)
    rw [ih, N.assoc]

theorem lift_isHom {M : Type} (N : MonoidData M) (g : α → M) : IsHom (wordMonoid α) N (lift N g) :=
  ⟨rfl, lift_appL N g⟩

/-- **Uniqueness**: a homomorphism is determined by its values on one-letter words. -/
theorem lift_unique {M : Type} (N : MonoidData M) (g : α → M) (f : Word α → M)
    (hf : IsHom (wordMonoid α) N f) (hg : ∀ a, f [a] = g a) (w : Word α) : f w = lift N g w := by
  induction w with
  | nil => exact hf.1
  | cons a w ih =>
    show f ((wordMonoid α).op [a] w) = N.op (g a) (lift N g w)
    rw [hf.2, hg, ih]

/-- Every word is the product of its letters. -/
theorem lift_letters (w : Word α) : lift (wordMonoid α) (fun a => [a]) w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show a :: lift (wordMonoid α) (fun a => [a]) w = a :: w
    rw [ih]

/-- Alphabet maps act by the induced homomorphisms. -/
theorem mapL_eq_lift (f : α → β) (w : Word α) : mapL f w = lift (wordMonoid β) (fun a => [f a]) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show f a :: mapL f w = f a :: lift (wordMonoid β) (fun a => [f a]) w
    rw [ih]

theorem mapL_isHom (f : α → β) : IsHom (wordMonoid α) (wordMonoid β) (mapL f) :=
  ⟨rfl, mapL_appL f⟩

theorem mapL_injective {f : α → β} (hf : Function.Injective f) : Function.Injective (mapL f) := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v => exact nomatch h
  | cons a u ih =>
    intro v h
    cases v with
    | nil => exact nomatch h
    | cons b v =>
      injection h with h1 h2
      rw [hf h1, ih h2]

theorem depth_mapL (f : α → β) (w : Word α) : depth (mapL f w) = depth w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show succ (depth (mapL f w)) = succ (depth w)
    rw [ih]

/-! ## Dependence on the alphabet -/

/-- Two distinct letters in the two orders give distinct words. -/
theorem two_letter_order {a c : α} (h : a ≠ c) : [a, c] ≠ [c, a] := by
  intro e
  injection e with h1 _
  exact h h1

theorem appL_noncomm {a c : α} (h : a ≠ c) : appL [a] [c] ≠ appL [c] [a] := two_letter_order h

theorem appL_cons_right_of_trivial (htriv : ∀ a c : α, a = c) (a : α) (u v : Word α) :
    appL v (a :: u) = a :: appL v u := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    show x :: appL v (a :: u) = a :: x :: appL v u
    rw [ih, htriv x a]

/-- **Commutativity classification**: word concatenation is commutative exactly when any two
letters of the alphabet are equal (empty or one-letter alphabets). -/
theorem appL_comm_iff : (∀ u v : Word α, appL u v = appL v u) ↔ ∀ a c : α, a = c := by
  constructor
  · intro h a c
    have e := h [a] [c]
    injection e
  · intro htriv u
    induction u with
    | nil => intro v; exact (appL_nil v).symm
    | cons a u ih =>
      intro v
      show a :: appL u v = appL v (a :: u)
      rw [ih v, appL_cons_right_of_trivial htriv]

/-- Over an empty alphabet the root is the only word. -/
theorem empty_alphabet_word (h : α → False) : (w : Word α) → w = []
  | [] => rfl
  | a :: _ => (h a).elim

/-- The unary word monoid is commutative. -/
theorem unary_appL_comm (u v : Word UnitChild) : appL u v = appL v u :=
  appL_comm_iff.mpr UnitChild.eq u v

/-- On unary words concatenation is the path addition of `TreeN`. -/
theorem unary_appL_eq_add (u v : Word UnitChild) : appL u v = u + v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show a :: appL u v = a :: (u + v)
    rw [ih]

/-! ## Local generator actions -/

/-- The generator action `s_c(w) = c :: w`. -/
def gen (c : α) (w : Word α) : Word α := c :: w

theorem gen_injective (c : α) : Function.Injective (gen c) := fun _ _ h => by
  injection h

theorem gen_distinct {c d : α} (h : c ≠ d) (w : Word α) : gen c w ≠ gen d w := fun e => by
  injection e with h1 _
  exact h h1

theorem gen_ne_self (c : α) (w : Word α) : gen c w ≠ w := fun e =>
  nomatch (appL_eq_self (m := [c]) e)

/-- The global left action of words on words. -/
def act (u w : Word α) : Word α := appL u w

theorem gen_eq_act (c : α) (w : Word α) : gen c w = act [c] w := rfl

theorem act_nil (w : Word α) : act [] w = w := rfl

theorem act_appL (u v w : Word α) : act (appL u v) w = act u (act v w) := appL_assoc u v w

theorem act_cons (c : α) (u w : Word α) : act (c :: u) w = gen c (act u w) := rfl

/-- **Order correspondence**: applying `s_d` and then `s_c` is the action of the word `[c, d]`
(the most recently applied generator is stored at the head). -/
theorem gen_comp (c d : α) (w : Word α) : gen c (gen d w) = act [c, d] w := rfl

/-- Every word is its own generator sequence applied to the root. -/
theorem act_root (w : Word α) : act w root = w := appL_nil w

/-- The generator sequence of a word is unique. -/
theorem act_root_injective {u v : Word α} (h : act u root = act v root) : u = v := by
  rw [act_root, act_root] at h
  exact h

theorem act_right_cancel {u v w : Word α} (h : act u w = act v w) : u = v := appL_right_cancel h

/-! ## Global versus local structure -/

theorem child_eq_act (v : Word α) (c : α) : c :: v = act [c] v := rfl

theorem depth_of_parent {p v : Word α} (h : IsParent p v) : depth v = succ (depth p) := by
  obtain ⟨c, hc⟩ := h
  rw [hc]
  rfl

/-- **The child family of a vertex is not closed under concatenation**: the concatenation of two
children of `v` is never a child of `v`. -/
theorem children_not_closed (v : Word α) (c d : α) : ¬ IsParent v (appL (c :: v) (d :: v)) := by
  intro h
  have e := depth_of_parent h
  rw [depth_appL] at e
  have e' : succ (depth v + succ (depth v)) = succ (depth v) := e
  have e'' := TreeN.eq_zero_of_add_eq_self (succ_injective e')
  exact succ_ne_zero _ e''

/-- The child families of different vertices are disjoint, and the label is recovered. -/
theorem child_address_injective {v v' : Word α} {c c' : α} (h : c :: v = c' :: v') :
    c = c' ∧ v = v' := by
  injection h with h1 h2
  exact ⟨h1, h2⟩

/-! ## The rooted tree from the word action -/

theorem isParent_iff_act (p v : Word α) : IsParent p v ↔ ∃ c, v = act [c] p := Iff.rfl

theorem isDesc_iff_act (x v : Word α) : IsDesc x v ↔ ∃ u, v = act u x := Iff.rfl

theorem isDesc_root (v : Word α) : IsDesc root v := ⟨v, (appL_nil v).symm⟩

theorem isDesc_trans {x y z : Word α} (h₁ : IsDesc x y) (h₂ : IsDesc y z) : IsDesc x z := by
  obtain ⟨l, hl⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨appL m l, by rw [hm, hl, appL_assoc]⟩

theorem isDesc_antisymm {x y : Word α} (h₁ : IsDesc x y) (h₂ : IsDesc y x) : x = y := by
  obtain ⟨l, hl⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  have e : appL (appL m l) x = x := by rw [appL_assoc, ← hl, ← hm]
  have e2 := appL_eq_self e
  cases l with
  | nil => exact hl.symm
  | cons a l =>
    cases m with
    | nil => exact nomatch e2
    | cons b m => exact nomatch e2

theorem isParent_isDesc {p v : Word α} (h : IsParent p v) : IsDesc p v := by
  obtain ⟨c, hc⟩ := h
  exact ⟨[c], hc⟩

/-! ## Address preservation -/

theorem edge_eq_edgeTo (e : Edge α) : e = edgeTo e.parent e.sym := Edge.ext rfl rfl

theorem edgeTo_injective {v v' : Word α} {c c' : α} (h : edgeTo v c = edgeTo v' c') :
    v = v' ∧ c = c' :=
  ⟨congrArg Edge.parent h, congrArg Edge.sym h⟩

theorem edgeChild_injective : Function.Injective (Edge.child (α := α)) :=
  fun _ _ h => Edge.eq_of_child h

/-- The child endpoints of edges are exactly the nonroot words. -/
theorem edgeChild_image (w : Word α) : (∃ e : Edge α, e.child = w) ↔ w ≠ [] := by
  constructor
  · intro ⟨e, he⟩ hw
    rw [hw, e.incid] at he
    exact nomatch he
  · intro hw
    cases w with
    | nil => exact absurd rfl hw
    | cons c v => exact ⟨edgeTo v c, rfl⟩

/-- Endpoint of a path started at `e`. -/
def pathEndFrom : Edge α → List (Edge α) → Word α
  | e, [] => e.child
  | _, f :: es => pathEndFrom f es

/-- Endpoint of a root path (the root for the empty path). -/
def pathEnd : List (Edge α) → Word α
  | [] => []
  | e :: es => pathEndFrom e es

theorem pathEndFrom_snoc (e : Edge α) (es : List (Edge α)) (f : Edge α) :
    pathEndFrom e (appL es [f]) = f.child := by
  induction es generalizing e with
  | nil => rfl
  | cons g es ih => exact ih g

theorem pathEnd_snoc (es : List (Edge α)) (f : Edge α) : pathEnd (appL es [f]) = f.child := by
  cases es with
  | nil => rfl
  | cons e es => exact pathEndFrom_snoc e es f

/-- **Reconstruction of a vertex from its root path.** -/
theorem pathEnd_rootEdges : (w : Word α) → pathEnd (rootEdges w) = w
  | [] => rfl
  | c :: w => pathEnd_snoc (rootEdges w) (edgeTo w c)

theorem rootEdges_injective : Function.Injective (rootEdges (α := α)) := fun u v h => by
  rw [← pathEnd_rootEdges u, ← pathEnd_rootEdges v, h]

/-- A directed root path determines its endpoint. -/
theorem dpath_root_endpoint {w w' : Word α} {es : List (Edge α)} (h : DPath root w es)
    (h' : DPath root w' es) : w = w' := by
  rw [← pathEnd_rootEdges w, ← pathEnd_rootEdges w', ← dpath_root_unique h, ← dpath_root_unique h']

end WordAlg
end LocalStar
end
