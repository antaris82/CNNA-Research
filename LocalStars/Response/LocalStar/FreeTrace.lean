module

public import LocalStar.GroundLevels
public import LocalStar.TreeCompose
public import Foundation.ListSums

@[expose] public section

/-!
# Task 12 — Part II. Free finite-terminal trace stability

All statements live on the existing finite addressed subtrees `FTree b` of the fixed word tree
and on the existing ambient operator carrier `Word (Child b) → Word (Child b) → QStar`; the free
response is the existing `FTree.dtnMat T B` (no grounding, wiring or identification).

* `proj S` — the **attachment projection** onto a finite subtree `S`: walk up the parent chain
  until `S` is met; words not below the anchor of `S` are sent to the anchor.
  `proj_mem` (it lands in `S`), `proj_of_mem` (identity on `S`), `proj_edge` (**every ambient
  edge not contained in `S` has endpoints with the same projection**: the complement of `S`
  consists of branches each attached to `S` at one vertex).
* `harm_sub_proj` — for `S ⊆ T` with every terminal of `T` in `S`, the harmonic extension on `T`
  is `harm S B f ∘ proj S`: it is constant on every attached branch, equal to its value at the
  attachment vertex (proved through the existing uniqueness theorem `harm_eq`).
* `energy_sub_trace` — the minimal energy is unchanged: the attached edges carry zero energy.
* **`dtnMat_sub_trace`** — the general free trace-invariance theorem: for finite subtrees
  `S ⊆ T`, a terminal set meeting `S`, and every terminal of `T` lying in `S`,
  `dtnMat T B = dtnMat S B` entrywise on the whole ambient carrier.
* `attach_dtn_general`, `attach_dtn_at` — attachment of a terminal-free block, the attachment
  vertex being allowed to be a terminal (generalizing `attach_dtn_invariant`, whose hypothesis
  `B p = false` is shown to be unnecessary).  `leaf_dtn_invariant` — nonterminal vertex removal.
* `hullOf l`, `hull B` — the **root-anchored terminal hull**: all words on root paths to the
  listed words, as an `FTree` with anchor `[]`.  H1 (finite: it is an `FTree`), H2
  (`hull_connected`), H3 (`hull_contains`), H4 (`hull_minimal`), H5 (`hull_complement`).
* **`dtnMat_hull`** — `Λ(T,B) = Λ(Hull_root(B),B)` for every root-anchored `T ⊇ B`, and
  **`dtnMat_eq_freeResp`** — `Λ(T,B) = freeResp B` for **every** finite subtree `T` containing
  `B`, whatever its anchor.
-/

open CSR CRing TField TOField FinSum ListOps
open LocalStar.Ground (Terminals)

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-! ## Elementary facts on descendants -/

theorem appL_self_nil {α : Type} {m q : List α} (h : appL m q = q) : m = [] := by
  cases m with
  | nil => rfl
  | cons x m' =>
    cases q with
    | nil => exact nomatch h
    | cons a q' =>
      have h' : x :: appL m' (a :: q') = a :: q' := h
      exact absurd (List.cons.inj h').2 (appL_cons_ne m' a q')

theorem isDesc_trans {x y z : Word (Child b)} (h₁ : Word.IsDesc x y) (h₂ : Word.IsDesc y z) :
    Word.IsDesc x z := by
  obtain ⟨l, hl⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨appL m l, by rw [hm, hl, appL_assoc]⟩

theorem isDesc_nil (x : Word (Child b)) : Word.IsDesc [] x := ⟨x, (appL_nil x).symm⟩

theorem eq_nil_of_isDesc_nil {x : Word (Child b)} (h : Word.IsDesc x []) : x = [] := by
  obtain ⟨l, hl⟩ := h
  exact appL_eq_nil hl.symm

theorem isDesc_cons_cases {x : Word (Child b)} {c : Child b} {p : Word (Child b)}
    (h : Word.IsDesc x (c :: p)) : x = c :: p ∨ Word.IsDesc x p := by
  obtain ⟨l, hl⟩ := h
  cases l with
  | nil => exact Or.inl hl.symm
  | cons y l' =>
    have h' : c :: p = y :: appL l' x := hl
    exact Or.inr ⟨l', (List.cons.inj h').2⟩

/-- A word is never below its own child. -/
theorem not_isDesc_child (c : Child b) (p : Word (Child b)) : ¬ Word.IsDesc (c :: p) p := by
  intro ⟨l, hl⟩
  exact appL_cons_ne l c p hl.symm

/-- If the root `[]` is a vertex, it is the anchor. -/
theorem anchor_eq_nil {T : FTree b} (h : InL [] T.verts) : T.anchor = [] :=
  eq_nil_of_isDesc_nil (T.desc [] h)

/-- A root-anchored finite subtree is closed under taking ancestors. -/
theorem mem_of_isDesc {T : FTree b} (hr : InL [] T.verts) :
    (t : Word (Child b)) → InL t T.verts → ∀ x, Word.IsDesc x t → InL x T.verts
  | [], _, x, hx => by rw [eq_nil_of_isDesc_nil hx]; exact hr
  | c :: p, ht, x, hx => by
    cases isDesc_cons_cases hx with
    | inl e => rw [e]; exact ht
    | inr hx' =>
      have hne : c :: p ≠ T.anchor := by rw [anchor_eq_nil hr]; exact fun e => nomatch e
      exact mem_of_isDesc hr p (T.closed c p ht hne) x hx'

/-! ## The attachment projection -/

/-- **Attachment projection** onto `S`: the first vertex of `S` on the upward parent chain
(the anchor of `S` if the chain misses `S`). -/
def proj (S : FTree b) : Word (Child b) → Word (Child b)
  | [] =>
    match memB ([] : Word (Child b)) S.verts with
    | true => []
    | false => S.anchor
  | c :: p =>
    match memB (c :: p) S.verts with
    | true => c :: p
    | false => proj S p

theorem proj_of_mem (S : FTree b) {x : Word (Child b)} (h : InL x S.verts) : proj S x = x := by
  cases x with
  | nil =>
    show (match memB ([] : Word (Child b)) S.verts with | true => [] | false => S.anchor) = []
    rw [memB_true h]
  | cons c p =>
    show (match memB (c :: p) S.verts with | true => c :: p | false => proj S p) = c :: p
    rw [memB_true h]

theorem proj_cons_not_mem (S : FTree b) {c : Child b} {p : Word (Child b)}
    (h : ¬ InL (c :: p) S.verts) : proj S (c :: p) = proj S p := by
  show (match memB (c :: p) S.verts with | true => c :: p | false => proj S p) = proj S p
  rw [memB_false h]

/-- The projection lands in `S`. -/
theorem proj_mem (S : FTree b) : (x : Word (Child b)) → InL (proj S x) S.verts
  | [] => by
    cases h : memB ([] : Word (Child b)) S.verts with
    | true => rw [proj_of_mem S ((memB_iff _ _).mp h)]; exact (memB_iff _ _).mp h
    | false =>
      show InL (match memB ([] : Word (Child b)) S.verts with | true => [] | false => S.anchor) S.verts
      rw [h]
      exact S.anchor_mem
  | c :: p => by
    cases h : memB (c :: p) S.verts with
    | true => rw [proj_of_mem S ((memB_iff _ _).mp h)]; exact (memB_iff _ _).mp h
    | false =>
      rw [proj_cons_not_mem S ((memB_false_iff _ _).mp h)]
      exact proj_mem S p

/-- Words whose whole ancestor chain avoids `S` project to the anchor of `S`. -/
theorem proj_avoid (S : FTree b) : (p : Word (Child b)) →
    (∀ q, Word.IsDesc q p → ¬ InL q S.verts) → proj S p = S.anchor
  | [], h => by
    show (match memB ([] : Word (Child b)) S.verts with | true => [] | false => S.anchor) = S.anchor
    rw [memB_false (h [] (Word.isDesc_refl _))]
  | c :: p, h => by
    rw [proj_cons_not_mem S (h _ (Word.isDesc_refl _))]
    exact proj_avoid S p (fun q hq => h q (Word.isDesc_cons c hq))

/-- **Branch structure of the complement**: a primitive edge `p — c :: p` that is not contained
in `S` has endpoints with the same projection onto `S`. -/
theorem proj_edge (S : FTree b) (c : Child b) (p : Word (Child b))
    (h : ¬ (InL (c :: p) S.verts ∧ InL p S.verts)) : proj S (c :: p) = proj S p := by
  cases hm : memB (c :: p) S.verts with
  | false => exact proj_cons_not_mem S ((memB_false_iff _ _).mp hm)
  | true =>
    have hcp := (memB_iff _ _).mp hm
    have hp : ¬ InL p S.verts := fun hp => h ⟨hcp, hp⟩
    have ha : c :: p = S.anchor := by
      cases decEq (c :: p) S.anchor with
      | isTrue e => exact e
      | isFalse ne => exact absurd (S.closed c p hcp ne) hp
    rw [proj_of_mem S hcp, proj_avoid S p (fun q hq hqS => not_isDesc_child c p (by
      rw [ha]; exact isDesc_trans (S.desc q hqS) hq))]
    exact ha

/-- Edge form of `proj_edge`. -/
theorem proj_edge' (S : FTree b) (e : Word.Edge (Child b))
    (h : ¬ (InL e.child S.verts ∧ InL e.parent S.verts)) : proj S e.child = proj S e.parent := by
  rw [e.incid] at h ⊢
  exact proj_edge S e.sym e.parent h

/-! ## Trace invariance under terminal-free complements -/

/-- The branch-constant extension `U = U_S ∘ proj S`. -/
def projExt (S : FTree b) (U : Word (Child b) → QStar) : Word (Child b) → QStar :=
  fun x => U (proj S x)

theorem projExt_of_mem (S : FTree b) (U : Word (Child b) → QStar) {x : Word (Child b)}
    (h : InL x S.verts) : projExt S U x = U x := by
  show U (proj S x) = U x
  rw [proj_of_mem S h]

/-- The extended potential carries no voltage across any edge outside `S`. -/
theorem dE_projExt_out (S : FTree b) (U : Word (Child b) → QStar) (e : Word.Edge (Child b))
    (h : ¬ (InL e.child S.verts ∧ InL e.parent S.verts)) : dE e (projExt S U) = 𝟘 := by
  show U (proj S e.child) + -U (proj S e.parent) = 𝟘
  rw [proj_edge' S e h, add_neg_cancel]

theorem dE_projExt_in (S : FTree b) (U : Word (Child b) → QStar) {e : Word.Edge (Child b)}
    (he : InL e S.edges) : dE e (projExt S U) = dE e U := by
  show projExt S U e.child + -projExt S U e.parent = U e.child + -U e.parent
  rw [projExt_of_mem S U (edge_child_mem he), projExt_of_mem S U (edge_parent_mem he)]

theorem edges_sub {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    (e : Word.Edge (Child b)) (he : InL e S.edges) : InL e T.edges :=
  (mem_edges_iff T e).mpr ⟨hsub _ (edge_parent_mem he), hsub _ (edge_child_mem he)⟩

theorem not_both_of_not_edge {S : FTree b} {e : Word.Edge (Child b)} (he : ¬ InL e S.edges) :
    ¬ (InL e.child S.verts ∧ InL e.parent S.verts) :=
  fun ⟨h1, h2⟩ => he ((mem_edges_iff S e).mpr ⟨h2, h1⟩)

/-- The Kirchhoff action of `T` on the extension equals the action of `S` on the original
potential, at every ambient address. -/
theorem actT_projExt {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    (U : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T (projExt S U) x = actT S U x := by
  rw [actT_eq, actT_eq]
  have hz : ∀ e, InL e T.edges → ¬ InL e S.edges → inc e x * dE e (projExt S U) = 𝟘 :=
    fun e _ hn => by rw [dE_projExt_out S U e (not_both_of_not_edge hn), mul_zero]
  rw [← sumL_sub_carrier (edges_nodup S) (edges_nodup T) (edges_sub hsub) hz]
  exact sumL_congr fun e he => by rw [dE_projExt_in S U he]

/-- The energy of `T` on the extension equals the energy of `S`: attached edges carry none. -/
theorem energyT_projExt {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    (U : Word (Child b) → QStar) : energyT T (projExt S U) = energyT S U := by
  show sumL T.edges (fun e => dE e (projExt S U) * dE e (projExt S U)) =
    sumL S.edges (fun e => dE e U * dE e U)
  have hz : ∀ e, InL e T.edges → ¬ InL e S.edges → dE e (projExt S U) * dE e (projExt S U) = 𝟘 :=
    fun e _ hn => by rw [dE_projExt_out S U e (not_both_of_not_edge hn), mul_zero]
  rw [← sumL_sub_carrier (edges_nodup S) (edges_nodup T) (edges_sub hsub) hz]
  exact sumL_congr fun e he => by rw [dE_projExt_in S U he]

/-- The extension of the harmonic potential of `S` is harmonic on `T` (terminals of `T` in `S`). -/
theorem isHarm_projExt {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    {B : Word (Child b) → Bool} (hterm : ∀ x, InL x T.verts → B x = true → InL x S.verts)
    (hB : BNonempty S B) (f : Word (Child b) → QStar) :
    IsHarm T B f (projExt S (harm S B f)) := by
  have hs := harm_spec S hB f
  refine ⟨fun x hx hb => ?_, fun x hx hb => ?_⟩
  · rw [projExt_of_mem S _ (hterm x hx hb)]
    exact hs.1 x (hterm x hx hb) hb
  · rw [actT_projExt hsub]
    cases hS : memB x S.verts with
    | true => exact hs.2 x ((memB_iff _ _).mp hS) hb
    | false => exact actT_out S _ ((memB_false_iff _ _).mp hS)

theorem bnonempty_sub {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    {B : Word (Child b) → Bool} (hB : BNonempty S B) : BNonempty T B :=
  match hB with | ⟨g, hg, hgB⟩ => ⟨g, hsub g hg, hgB⟩

/-- **Branch-constant harmonic extension**: on `T ⊇ S` (all terminals of `T` in `S`) the harmonic
extension at every vertex `x` of `T` equals the harmonic extension on `S` at the attachment
vertex `proj S x`; in particular it is constant on every attached branch. -/
theorem harm_sub_proj {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    {B : Word (Child b) → Bool} (hterm : ∀ x, InL x T.verts → B x = true → InL x S.verts)
    (hB : BNonempty S B) (f : Word (Child b) → QStar) :
    ∀ x, InL x T.verts → harm T B f x = harm S B f (proj S x) :=
  harm_eq T (bnonempty_sub hsub hB) (isHarm_projExt hsub hterm hB f)

/-- **Zero additional energy**: the minimal Dirichlet energy on `T` equals that on `S`. -/
theorem energy_sub_trace {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    {B : Word (Child b) → Bool} (hterm : ∀ x, InL x T.verts → B x = true → InL x S.verts)
    (hB : BNonempty S B) (f : Word (Child b) → QStar) :
    energyT T (harm T B f) = energyT S (harm S B f) := by
  rw [energyT_congr_fun T (harm_sub_proj hsub hterm hB f)]
  exact energyT_projExt hsub (harm S B f)

/-- **General free trace-invariance theorem.**  Let `S ⊆ T` be finite addressed subtrees and `B`
a terminal selector meeting `S` such that every terminal vertex of `T` lies in `S`.  Then the free
DtN responses agree entrywise on the whole ambient carrier. -/
theorem dtnMat_sub_trace {S T : FTree b} (hsub : ∀ x, InL x S.verts → InL x T.verts)
    {B : Word (Child b) → Bool} (hterm : ∀ x, InL x T.verts → B x = true → InL x S.verts)
    (hB : BNonempty S B) (x y : Word (Child b)) : dtnMat T B x y = dtnMat S B x y := by
  show dtn T B (pt y) x = dtn S B (pt y) x
  rw [dtn_eq_of_harm T (bnonempty_sub hsub hB) (isHarm_projExt hsub hterm hB (pt y)),
    actT_projExt hsub]
  rfl

/-! ## Attachment and leaf elimination -/

/-- **General terminal-free attachment.**  If `T` is glued from `T₁` and `T₂` and every terminal
vertex of the attached block `T₂` already belongs to `T₁` (e.g. the attachment vertex, which may be
a terminal), the response of `T` equals the response of `T₁`. -/
theorem attach_dtn_general {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {B : Word (Child b) → Bool}
    (hB : BNonempty T₁ B) (h₂ : ∀ x, InL x T₂.verts → B x = true → InL x T₁.verts)
    (x y : Word (Child b)) : dtnMat T B x y = dtnMat T₁ B x y :=
  dtnMat_sub_trace (block_sub G).1 (fun z hz hb => by
    cases (G.verts_iff z).mp hz with
    | inl h => exact h
    | inr h => exact h₂ z h hb) hB x y

/-- **Attachment at one vertex `p`, which may be a terminal.**  All vertices of the attached
block other than `p` are nonterminal; no hypothesis on `B p` is needed. -/
theorem attach_dtn_at {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {B : Word (Child b) → Bool}
    (hB : BNonempty T₁ B) {p : Word (Child b)} (hp₁ : InL p T₁.verts)
    (hB₂ : ∀ x, InL x T₂.verts → x ≠ p → B x = false) (x y : Word (Child b)) :
    dtnMat T B x y = dtnMat T₁ B x y :=
  attach_dtn_general G hB (fun z hz hb => by
    cases decEq z p with
    | isTrue e => rw [e]; exact hp₁
    | isFalse ne => rw [hB₂ z hz ne] at hb; exact nomatch hb) x y

/-- **Attachment at a terminal vertex** (the case excluded by `attach_dtn_invariant`). -/
theorem attach_dtn_at_terminal {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {B : Word (Child b) → Bool}
    {p : Word (Child b)} (hp₁ : InL p T₁.verts) (hpB : B p = true)
    (hB₂ : ∀ x, InL x T₂.verts → x ≠ p → B x = false) (x y : Word (Child b)) :
    dtnMat T B x y = dtnMat T₁ B x y :=
  attach_dtn_at G ⟨p, hp₁, hpB⟩ hp₁ hB₂ x y

/-- **Nonterminal vertex elimination.**  If `T'` is an admissible finite subtree whose vertices
are those of `T` other than the nonterminal vertex `v` (e.g. `v` a leaf), the responses agree. -/
theorem leaf_dtn_invariant {T T' : FTree b} {v : Word (Child b)}
    (hT' : ∀ x, InL x T'.verts ↔ (InL x T.verts ∧ x ≠ v)) {B : Word (Child b) → Bool}
    (hv : B v = false) (hB : BNonempty T' B) (x y : Word (Child b)) :
    dtnMat T B x y = dtnMat T' B x y :=
  dtnMat_sub_trace (fun z hz => ((hT' z).mp hz).1) (fun z hz hb => (hT' z).mpr ⟨hz, fun e => by
    rw [e, hv] at hb; exact nomatch hb⟩) hB x y

/-! ## The root-anchored terminal hull -/

/-- All ancestors of a word, itself included (structural recursion). -/
def ancL : Word (Child b) → List (Word (Child b))
  | [] => [[]]
  | c :: p => (c :: p) :: ancL p

theorem mem_ancL_iff : (t x : Word (Child b)) → (InL x (ancL t) ↔ Word.IsDesc x t)
  | [], x => ⟨fun h => by
      cases h with
      | inl e => rw [e]; exact Word.isDesc_refl _
      | inr h => exact h.elim,
    fun h => Or.inl (eq_nil_of_isDesc_nil h)⟩
  | c :: p, x => ⟨fun h => by
      cases h with
      | inl e => rw [e]; exact Word.isDesc_refl _
      | inr h => exact Word.isDesc_cons c ((mem_ancL_iff p x).mp h),
    fun h => by
      cases isDesc_cons_cases h with
      | inl e => exact Or.inl e
      | inr h' => exact Or.inr ((mem_ancL_iff p x).mpr h')⟩

/-! Generic list deduplication is provided by Foundation.ListSums. -/

/-- The vertex list of the root-anchored hull of the words `l`. -/
def hullVerts (l : List (Word (Child b))) : List (Word (Child b)) := dedupL (bindL ancL l)

theorem mem_hullVerts (l : List (Word (Child b))) (x : Word (Child b)) :
    InL x (hullVerts l) ↔ ∃ t, InL t l ∧ Word.IsDesc x t := by
  unfold hullVerts
  rw [mem_dedupL, inL_bindL_iff]
  exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, (mem_ancL_iff t x).mp hx⟩,
    fun ⟨t, ht, hx⟩ => ⟨t, ht, (mem_ancL_iff t x).mpr hx⟩⟩

/-- **The root-anchored hull** of a nonempty finite list of addresses: the union of all
primitive root paths to the listed addresses, as a finite subtree with anchor `[]`. -/
def hullOf (l : List (Word (Child b))) (hne : ∃ x, InL x l) : FTree b where
  anchor := []
  verts := hullVerts l
  nodup := nodup_dedupL _
  anchor_mem := match hne with
    | ⟨t, ht⟩ => (mem_hullVerts l []).mpr ⟨t, ht, isDesc_nil t⟩
  desc := fun x _ => isDesc_nil x
  closed := fun c p h _ => match (mem_hullVerts l (c :: p)).mp h with
    | ⟨t, ht, hd⟩ => (mem_hullVerts l p).mpr ⟨t, ht, isDesc_trans (Word.isDesc_cons c (Word.isDesc_refl p)) hd⟩

theorem mem_hullOf (l : List (Word (Child b))) (hne : ∃ x, InL x l) (x : Word (Child b)) :
    InL x (hullOf l hne).verts ↔ ∃ t, InL t l ∧ Word.IsDesc x t := mem_hullVerts l x

theorem hullOf_root (l : List (Word (Child b))) (hne : ∃ x, InL x l) :
    InL [] (hullOf l hne).verts := (hullOf l hne).anchor_mem

/-- **H3**: the listed addresses lie in their hull. -/
theorem hullOf_contains (l : List (Word (Child b))) (hne : ∃ x, InL x l) {x : Word (Child b)}
    (hx : InL x l) : InL x (hullOf l hne).verts :=
  (mem_hullOf l hne x).mpr ⟨x, hx, Word.isDesc_refl x⟩

/-- **H4**: every root-anchored finite subtree containing the listed addresses contains their
hull. -/
theorem hullOf_minimal (l : List (Word (Child b))) (hne : ∃ x, InL x l) {T : FTree b}
    (hr : InL [] T.verts) (hl : ∀ x, InL x l → InL x T.verts) :
    ∀ x, InL x (hullOf l hne).verts → InL x T.verts := fun x hx =>
  match (mem_hullOf l hne x).mp hx with
  | ⟨t, ht, hd⟩ => mem_of_isDesc hr t (hl t ht) x hd

/-- The root-anchored terminal hull `Hull_root(B)`. -/
def hull (B : Terminals b) : FTree b := hullOf B.list B.nonempty

/-- The exhaustion-independent free finite-terminal response: the free DtN response of the
canonical hull (no new limiting object; this is an existing finite response). -/
def freeResp (B : Terminals b) (x y : Word (Child b)) : QStar := dtnMat (hull B) B.memB x y

theorem hull_anchor (B : Terminals b) : (hull B).anchor = [] := rfl

/-- **H1/H2**: the hull is a finite (`FTree`) connected subtree: any two of its vertices are
joined by a walk along its own primitive edges. -/
theorem hull_connected (B : Terminals b) {x y : Word (Child b)} (hx : InL x (hull B).verts)
    (hy : InL y (hull B).verts) :
    ∃ es, Word.Walk x y es ∧ ∀ e, InL e es → InL e (hull B).edges :=
  connected (hull B) hx hy

/-- **H3**. -/
theorem hull_contains (B : Terminals b) {x : Word (Child b)} (hx : InL x B.list) :
    InL x (hull B).verts := hullOf_contains B.list B.nonempty hx

/-- **H4**. -/
theorem hull_minimal (B : Terminals b) {T : FTree b} (hr : InL [] T.verts)
    (hB : ∀ x, InL x B.list → InL x T.verts) : ∀ x, InL x (hull B).verts → InL x T.verts :=
  hullOf_minimal B.list B.nonempty hr hB

theorem hull_bnonempty (B : Terminals b) : BNonempty (hull B) B.memB :=
  match B.nonempty with
  | ⟨x, hx⟩ => ⟨x, hull_contains B hx, memB_true hx⟩

theorem terminal_mem_list {B : Terminals b} {x : Word (Child b)} (h : B.memB x = true) :
    InL x B.list := (memB_iff _ _).mp h

/-- **H5**: in a root-anchored `T ⊇ B`, every vertex outside the hull is nonterminal, and every
primitive edge not contained in the hull joins two words with the same attachment vertex
`proj (hull B)` in the hull: the complement is a union of terminal-free branches attached at
single hull vertices. -/
theorem hull_complement (B : Terminals b) :
    (∀ x, ¬ InL x (hull B).verts → B.memB x = false) ∧
      (∀ x, InL (proj (hull B) x) (hull B).verts) ∧
      (∀ x, InL x (hull B).verts → proj (hull B) x = x) ∧
      (∀ e : Word.Edge (Child b), ¬ (InL e.child (hull B).verts ∧ InL e.parent (hull B).verts) →
        proj (hull B) e.child = proj (hull B) e.parent) :=
  ⟨fun x hx => by
    cases h : B.memB x with
    | false => rfl
    | true => exact absurd (hull_contains B (terminal_mem_list h)) hx,
   proj_mem (hull B), fun _ h => proj_of_mem (hull B) h, proj_edge' (hull B)⟩

/-! ## Free finite-terminal trace invariance -/

/-- **Finite terminal trace theorem (root-anchored form)**: for every root-anchored finite subtree
`T` containing the nonempty terminal set `B`, `Λ(T,B) = Λ(Hull_root(B),B)` entrywise on the
ambient carrier. -/
theorem dtnMat_hull (B : Terminals b) {T : FTree b} (hr : InL [] T.verts)
    (hB : ∀ x, InL x B.list → InL x T.verts) (x y : Word (Child b)) :
    dtnMat T B.memB x y = freeResp B x y :=
  dtnMat_sub_trace (hull_minimal B hr hB) (fun _ _ hz => hull_contains B (terminal_mem_list hz))
    (hull_bnonempty B) x y

/-- **Finite terminal trace theorem (anchor-free form)**: for **every** finite addressed subtree
`T` containing `B` (any anchor, in particular not necessarily root-anchored, and including the
minimal connecting subtree of `B` whenever it is given as an `FTree`),
`Λ(T,B) = freeResp B`.  The free response depends only on the fixed tree and on `B`. -/
theorem dtnMat_eq_freeResp (B : Terminals b) {T : FTree b} (hB : ∀ x, InL x B.list → InL x T.verts)
    (x y : Word (Child b)) : dtnMat T B.memB x y = freeResp B x y := by
  have hne : ∃ x, InL x T.verts := ⟨T.anchor, T.anchor_mem⟩
  have hT : BNonempty T B.memB := match B.nonempty with
    | ⟨z, hz⟩ => ⟨z, hB z hz, memB_true hz⟩
  rw [← dtnMat_sub_trace (S := T) (T := hullOf T.verts hne) (fun z hz => hullOf_contains _ hne hz)
    (fun z _ hz => hB z (terminal_mem_list hz)) hT x y]
  exact dtnMat_hull B (hullOf_root _ hne) (fun z hz => hullOf_contains _ hne (hB z hz)) x y

/-- Two finite subtrees containing `B` have the same free response. -/
theorem dtnMat_two_trees (B : Terminals b) {T T' : FTree b} (hB : ∀ x, InL x B.list → InL x T.verts)
    (hB' : ∀ x, InL x B.list → InL x T'.verts) (x y : Word (Child b)) :
    dtnMat T B.memB x y = dtnMat T' B.memB x y :=
  (dtnMat_eq_freeResp B hB x y).trans (dtnMat_eq_freeResp B hB' x y).symm

end FTree

end LocalStar
end
