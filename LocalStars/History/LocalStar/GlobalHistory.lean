module

public import LocalStar.LocalHistory
public import LocalStar.TreeDirichlet

@[expose] public section

/-!
# Task 11 — finite global construction histories in the fixed tree

All finite subnetworks are the existing addressed subtrees `FTree b` of the fixed ambient word
tree; no second finite-tree carrier is introduced.  Primitive vertices and edges are inherited
(`FTree.IsEdge` only depends on the vertex set, `FTree.mem_edges_congr`).

* `FTree.Sub` — inclusion of finite subnetworks (and of their primitive edges, `sub_edges`).
* **Static history independence** (`lapT_congr_verts`, `dtnMat_congr_verts`): the Kirchhoff
  operator and every DtN response depend only on the final vertex *set* and the terminal set —
  not on the enumeration, hence not on the order in which a construction listed the vertices.
* `GlobalHistory` — nested lists of subtrees; `inducedLocal` — the local selection history induced
  at a center; it is nested whenever the global history is.
* **Event schedules** `Ev b = (center, child)`: one primitive edge `edgeTo p c` and its new vertex
  `c :: p` per event.  `SchedAdm` is the explicit dependency condition (the center is already
  present, the new vertex is not); `schedTree` builds the actual `FTree`.  A valid history is a
  linear ordering compatible with this dependency relation; arbitrary vertex orderings are not
  admissible.
* **Reconstruction** (`sched_reconstruct`): a schedule is determined by its local orders at all
  centers *together with* its center sequence (the interleaving data).
* **Noninjectivity of local data** (`interleave_*`): two different admissible schedules with
  identical local orders at every center and the same final vertex set (hence equal final
  Kirchhoff operators and DtN responses for every terminal set).
* **Exchange of independent events** (`sched_swap_adm_iff`): swapping two adjacent events keeps
  admissibility iff the later one does not use the vertex created by the earlier one.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-! ## Inclusion of finite subnetworks -/

/-- Inclusion of finite addressed subnetworks. -/
def Sub (T T' : FTree b) : Prop := ∀ x, InL x T.verts → InL x T'.verts

theorem sub_refl (T : FTree b) : Sub T T := fun _ h => h

theorem sub_trans {T T' T'' : FTree b} (h₁ : Sub T T') (h₂ : Sub T' T'') : Sub T T'' :=
  fun x h => h₂ x (h₁ x h)

/-- Primitive edges are inherited: inclusion of vertex sets includes the edge sets. -/
theorem sub_edges {T T' : FTree b} (h : Sub T T') {e : Word.Edge (Child b)} (he : InL e T.edges) :
    InL e T'.edges := by
  rw [mem_edges_iff] at he ⊢
  exact ⟨h _ he.1, h _ he.2⟩

/-! ## Static history independence: dependence on the final vertex set only

The existing results `FTree.lapT_congr_verts`, `FTree.actT_congr_verts` and
`FTree.dtnMat_congr_verts` state that the Kirchhoff operator and every DtN response depend only on
the vertex *set*; they are reused below. -/

end FTree

open FTree

variable {b : TreeN}

/-! ## Global histories and induced local histories -/

/-- The local child selection of a finite subnetwork at a center `v`. -/
def localSel (T : FTree b) (v : Word (Child b)) : Sel b := fun c => T.memV (c :: v)

theorem localSel_mono {T T' : FTree b} (h : Sub T T') (v : Word (Child b)) (c : Child b)
    (hc : localSel T v c = true) : localSel T' v c = true :=
  memB_true (h _ ((memB_iff _ _).mp hc))

/-- A finite global history `T_m ⊇ ⋯ ⊇ T_0` (latest first) of subnetworks of the fixed tree. -/
structure GlobalHistory (b : TreeN) where
  final : FTree b
  earlier : List (FTree b)

/-- Nestedness of a list of subnetworks (latest first). -/
def NestedT : FTree b → List (FTree b) → Prop
  | _, [] => True
  | T, T' :: l => Sub T' T ∧ NestedT T' l

/-- The local selection history induced at the center `v`. -/
def GlobalHistory.inducedLocal (H : GlobalHistory b) (v : Word (Child b)) : LocalHistory b :=
  ⟨v, localSel H.final v, mapL (fun T => localSel T v) H.earlier⟩

theorem nested_induced : (T : FTree b) → (l : List (FTree b)) → NestedT T l → (v : Word (Child b)) →
    Nested (localSel T v) (mapL (fun T => localSel T v) l)
  | _, [], _, _ => trivial
  | _, T' :: l, h, v => ⟨localSel_mono h.1 v, nested_induced T' l h.2 v⟩

/-- **Compatibility**: a nested global history induces an admissible (nested) local history at
every center. -/
theorem inducedLocal_admissible (H : GlobalHistory b) (hH : NestedT H.final H.earlier)
    (v : Word (Child b)) : (H.inducedLocal v).Admissible :=
  nested_induced H.final H.earlier hH v

/-! ## Event schedules -/

/-- A construction event: select the primitive edge `edgeTo p c` and its new vertex `c :: p`. -/
abbrev Ev (b : TreeN) : Type := Word (Child b) × Child b

/-- The vertex list after a schedule (latest first), starting from the anchor `a`. -/
def vertsOf (a : Word (Child b)) : List (Ev b) → List (Word (Child b))
  | [] => [a]
  | e :: E => (e.2 :: e.1) :: vertsOf a E

/-- **Admissibility (dependency condition)**: every event's center is already present and its new
vertex is not. -/
def SchedAdm (a : Word (Child b)) : List (Ev b) → Prop
  | [] => True
  | e :: E => InL e.1 (vertsOf a E) ∧ ¬ InL (e.2 :: e.1) (vertsOf a E) ∧ SchedAdm a E

theorem vertsOf_nodup (a : Word (Child b)) : (E : List (Ev b)) → SchedAdm a E → NodupL (vertsOf a E)
  | [], _ => ⟨fun h => h, trivial⟩
  | _ :: E, h => ⟨h.2.1, vertsOf_nodup a E h.2.2⟩

theorem vertsOf_anchor (a : Word (Child b)) : (E : List (Ev b)) → InL a (vertsOf a E)
  | [] => Or.inl rfl
  | _ :: E => Or.inr (vertsOf_anchor a E)

theorem vertsOf_desc (a : Word (Child b)) : (E : List (Ev b)) → SchedAdm a E →
    ∀ x, InL x (vertsOf a E) → Word.IsDesc a x
  | [], _, x, h => by
    cases h with
    | inl e => rw [e]; exact Word.isDesc_refl a
    | inr h => exact h.elim
  | e :: E, h, x, hx => by
    cases hx with
    | inl hx => rw [hx]; exact Word.isDesc_cons e.2 (vertsOf_desc a E h.2.2 e.1 h.1)
    | inr hx => exact vertsOf_desc a E h.2.2 x hx

theorem vertsOf_closed (a : Word (Child b)) : (E : List (Ev b)) → SchedAdm a E →
    ∀ (c : Child b) (p : Word (Child b)), InL (c :: p) (vertsOf a E) → c :: p ≠ a → InL p (vertsOf a E)
  | [], _, c, p, h, hne => by
    cases h with
    | inl e => exact absurd e hne
    | inr h => exact h.elim
  | e :: E, h, c, p, hx, hne => by
    cases hx with
    | inl hx =>
      have hp : p = e.1 := (List.cons.inj hx).2
      rw [hp]
      exact Or.inr h.1
    | inr hx => exact Or.inr (vertsOf_closed a E h.2.2 c p hx hne)

/-- The finite subnetwork built by an admissible schedule. -/
def schedTree (a : Word (Child b)) (E : List (Ev b)) (h : SchedAdm a E) : FTree b where
  anchor := a
  verts := vertsOf a E
  nodup := vertsOf_nodup a E h
  anchor_mem := vertsOf_anchor a E
  desc := vertsOf_desc a E h
  closed := vertsOf_closed a E h

/-- The global history of an admissible schedule (all suffixes). -/
def schedStages (a : Word (Child b)) : (E : List (Ev b)) → SchedAdm a E → List (FTree b)
  | [], _ => []
  | _ :: E, h => schedTree a E h.2.2 :: schedStages a E h.2.2

def schedHist (a : Word (Child b)) (E : List (Ev b)) (h : SchedAdm a E) : GlobalHistory b :=
  ⟨schedTree a E h, schedStages a E h⟩

theorem schedHist_nested (a : Word (Child b)) : (E : List (Ev b)) → (h : SchedAdm a E) →
    NestedT (schedTree a E h) (schedStages a E h)
  | [], _ => trivial
  | _ :: E, h => ⟨fun _ hx => Or.inr hx, schedHist_nested a E h.2.2⟩

/-! ## Local orders and the interleaving data -/

/-- The local order of child selections at the center `v` (latest first). -/
def locOrd (v : Word (Child b)) : List (Ev b) → List (Child b)
  | [] => []
  | e :: E => if e.1 = v then e.2 :: locOrd v E else locOrd v E

/-- The sequence of centers (the interleaving of the local orders). -/
def centerSeq (E : List (Ev b)) : List (Word (Child b)) := mapL Prod.fst E

theorem locOrd_cons_self (e : Ev b) (E : List (Ev b)) : locOrd e.1 (e :: E) = e.2 :: locOrd e.1 E := by
  show (if e.1 = e.1 then e.2 :: locOrd e.1 E else locOrd e.1 E) = _
  rw [ite_eq_left rfl]

theorem locOrd_cons_ne (e : Ev b) (E : List (Ev b)) {v : Word (Child b)} (h : e.1 ≠ v) :
    locOrd v (e :: E) = locOrd v E := by
  show (if e.1 = v then e.2 :: locOrd v E else locOrd v E) = _
  rw [ite_eq_right h]

/-- **Reconstruction theorem**: a schedule is determined by its center sequence together with
its local orders at all centers. -/
theorem sched_reconstruct : (E₁ E₂ : List (Ev b)) → centerSeq E₁ = centerSeq E₂ →
    (∀ v, locOrd v E₁ = locOrd v E₂) → E₁ = E₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | e₁ :: E₁, e₂ :: E₂, hc, hl => by
    have hp : e₁.1 = e₂.1 := (List.cons.inj hc).1
    have hcs : centerSeq E₁ = centerSeq E₂ := (List.cons.inj hc).2
    have h1 := hl e₁.1
    rw [locOrd_cons_self, hp, locOrd_cons_self] at h1
    have hcc : e₁.2 = e₂.2 := (List.cons.inj h1).1
    have hl' : ∀ v, locOrd v E₁ = locOrd v E₂ := fun v => by
      cases decEq e₁.1 v with
      | isTrue e => rw [← e, hp]; exact (List.cons.inj h1).2
      | isFalse n =>
        have h2 := hl v
        rw [locOrd_cons_ne e₁ E₁ n, locOrd_cons_ne e₂ E₂ (fun e => n (hp.trans e))] at h2
        exact h2
    have he : e₁ = e₂ := by
      cases e₁
      cases e₂
      cases hp
      cases hcc
      rfl
    rw [he, sched_reconstruct E₁ E₂ hcs hl']

/-! ## The interleaving example: equal local data, different global histories -/

section Interleave

variable (v : Word (Child b)) (c d : Child b)

/-- `E₁ = [(c::v, c), (v, d), (v, c)]` (latest first): select `c`, then `d` at `v`, then `c` at
`c :: v`. -/
def interE₁ : List (Ev b) := [(c :: v, c), (v, d), (v, c)]

/-- `E₂ = [(v, d), (c::v, c), (v, c)]`: the same local orders, interleaved differently. -/
def interE₂ : List (Ev b) := [(v, d), (c :: v, c), (v, c)]

theorem cons_ne_self (x : Child b) (w : Word (Child b)) : x :: w ≠ w := fun e =>
  word_ne_child w x e.symm

theorem cons_ne_cons_of_ne {x y : Child b} {w w' : Word (Child b)} (h : x ≠ y) : x :: w ≠ y :: w' :=
  fun e => h (List.cons.inj e).1

theorem cons_ne_cons_of_ne' {x y : Child b} {w w' : Word (Child b)} (h : w ≠ w') : x :: w ≠ y :: w' :=
  fun e => h (List.cons.inj e).2

theorem interleave_adm₁ (hcd : c ≠ d) : SchedAdm v (interE₁ v c d) := by
  refine ⟨Or.inr (Or.inl rfl), ?_, Or.inr (Or.inl rfl), ?_, Or.inl rfl, ?_, trivial⟩
  · intro h
    rcases h with h | h | h | h
    · exact cons_ne_cons_of_ne hcd h
    · exact cons_ne_cons_of_ne' (cons_ne_self c v) h
    · exact word_ne_grandchild v c c h.symm
    · exact h.elim
  · intro h
    rcases h with h | h | h
    · exact cons_ne_cons_of_ne (fun e => hcd e.symm) h
    · exact cons_ne_self d v h
    · exact h.elim
  · intro h
    rcases h with h | h
    · exact cons_ne_self c v h
    · exact h.elim

theorem interleave_adm₂ (hcd : c ≠ d) : SchedAdm v (interE₂ v c d) := by
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_, Or.inl rfl, ?_, Or.inl rfl, ?_, trivial⟩
  · intro h
    rcases h with h | h | h | h
    · exact cons_ne_cons_of_ne' (fun e => cons_ne_self c v e.symm) h
    · exact cons_ne_cons_of_ne (fun e => hcd e.symm) h
    · exact cons_ne_self d v h
    · exact h.elim
  · intro h
    rcases h with h | h | h
    · exact cons_ne_cons_of_ne' (cons_ne_self c v) h
    · exact word_ne_grandchild v c c h.symm
    · exact h.elim
  · intro h
    rcases h with h | h
    · exact cons_ne_self c v h
    · exact h.elim

/-- The two schedules are different (as labelled histories). -/
theorem interleave_ne : interE₁ v c d ≠ interE₂ v c d := fun e => by
  have h := (List.cons.inj e).1
  exact cons_ne_self c v (Prod.mk.inj h).1

/-- **Same local orders at every center.** -/
theorem interleave_locOrd (u : Word (Child b)) : locOrd u (interE₁ v c d) = locOrd u (interE₂ v c d) := by
  show locOrd u ((c :: v, c) :: (v, d) :: (v, c) :: []) = locOrd u ((v, d) :: (c :: v, c) :: (v, c) :: [])
  by_cases h1 : c :: v = u
  · subst h1
    have hv : v ≠ c :: v := word_ne_child v c
    rw [locOrd_cons_self (c :: v, c), locOrd_cons_ne (v, d) _ hv, locOrd_cons_ne (v, c) _ hv,
      locOrd_cons_ne (v, d) _ hv, locOrd_cons_self (c :: v, c), locOrd_cons_ne (v, c) _ hv]
  · by_cases h2 : v = u
    · subst h2
      rw [locOrd_cons_ne (c :: v, c) _ h1, locOrd_cons_self (v, d), locOrd_cons_self (v, d),
        locOrd_cons_ne (c :: v, c) _ h1]
    · rw [locOrd_cons_ne (c :: v, c) _ h1, locOrd_cons_ne (v, d) _ h2, locOrd_cons_ne (v, c) _ h2,
        locOrd_cons_ne (v, d) _ h2, locOrd_cons_ne (c :: v, c) _ h1, locOrd_cons_ne (v, c) _ h2]

/-- **Same final vertex set.** -/
theorem interleave_verts (x : Word (Child b)) :
    InL x (vertsOf v (interE₁ v c d)) ↔ InL x (vertsOf v (interE₂ v c d)) := by
  show (x = c :: c :: v ∨ x = d :: v ∨ x = c :: v ∨ x = v ∨ False) ↔
    (x = d :: v ∨ x = c :: c :: v ∨ x = c :: v ∨ x = v ∨ False)
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- **Static history independence for the example**: the two different global histories have the
same final Kirchhoff operator and the same final DtN response for every terminal set. -/
theorem interleave_static (hcd : c ≠ d) {B : Word (Child b) → Bool}
    (hB : FTree.BNonempty (schedTree v (interE₁ v c d) (interleave_adm₁ v c d hcd)) B) (x y : Word (Child b)) :
    FTree.lapT (schedTree v (interE₁ v c d) (interleave_adm₁ v c d hcd)) x y =
        FTree.lapT (schedTree v (interE₂ v c d) (interleave_adm₂ v c d hcd)) x y ∧
      FTree.dtnMat (schedTree v (interE₁ v c d) (interleave_adm₁ v c d hcd)) B x y =
        FTree.dtnMat (schedTree v (interE₂ v c d) (interleave_adm₂ v c d hcd)) B x y :=
  ⟨lapT_congr_verts (interleave_verts v c d) x y, dtnMat_congr_verts (interleave_verts v c d) hB x y⟩

/-- The center sequences differ: they carry exactly the interleaving information. -/
theorem interleave_centers_ne : centerSeq (interE₁ v c d) ≠ centerSeq (interE₂ v c d) := fun e =>
  cons_ne_self c v (List.cons.inj e).1

end Interleave

/-! ## Exchange of adjacent independent events -/

/-- **Exchange criterion**: in an admissible schedule `e₂ :: e₁ :: E`, swapping the two latest
events keeps admissibility iff `e₂` does not use the vertex created by `e₁`.  The final vertex
set is unchanged by the swap. -/
theorem sched_swap_adm_iff (a : Word (Child b)) (e₁ e₂ : Ev b) (E : List (Ev b))
    (h : SchedAdm a (e₂ :: e₁ :: E)) :
    SchedAdm a (e₁ :: e₂ :: E) ↔ e₂.1 ≠ e₁.2 :: e₁.1 := by
  obtain ⟨h21, h22, h11, h12, hE⟩ := h
  constructor
  · intro ⟨_, _, h3, _, _⟩ e
    rw [e] at h3
    exact h12 h3
  · intro hne
    have hq : InL e₂.1 (vertsOf a E) := by
      cases h21 with
      | inl e => exact absurd e hne
      | inr h => exact h
    refine ⟨Or.inr h11, ?_, hq, fun hm => h22 (Or.inr hm), hE⟩
    intro hm
    cases hm with
    | inl e => exact h22 (Or.inl e.symm)
    | inr hm => exact h12 hm

theorem sched_swap_verts (a : Word (Child b)) (e₁ e₂ : Ev b) (E : List (Ev b)) (x : Word (Child b)) :
    InL x (vertsOf a (e₂ :: e₁ :: E)) ↔ InL x (vertsOf a (e₁ :: e₂ :: E)) := by
  show (x = e₂.2 :: e₂.1 ∨ x = e₁.2 :: e₁.1 ∨ InL x (vertsOf a E)) ↔
    (x = e₁.2 :: e₁.1 ∨ x = e₂.2 :: e₂.1 ∨ InL x (vertsOf a E))
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- **Dependent events cannot be exchanged**: selecting `c :: p` and then one of its children is
an admissible schedule whose swap is inadmissible. -/
theorem sched_dependent_not_swappable (a : Word (Child b)) (p : Word (Child b)) (c d : Child b)
    (E : List (Ev b)) (h : SchedAdm a ((c :: p, d) :: (p, c) :: E)) :
    ¬ SchedAdm a ((p, c) :: (c :: p, d) :: E) := fun h' =>
  ((sched_swap_adm_iff a (p, c) (c :: p, d) E h).mp h') rfl


end LocalStar
end
