import Rootless_F2.F2c1GlueTransport
import LocalStar.Classification

open ListOps CSR CRing TField TOField FinSum

namespace LocalStar

namespace FTree

variable {b : TreeN}

structure OverlapData (T T₁ T₂ : FTree b) : Prop where
  verts_iff : ∀ x, InL x T.verts ↔ InL x T₁.verts ∨ InL x T₂.verts
  edges_iff : ∀ e, InL e T.edges ↔ InL e T₁.edges ∨ InL e T₂.edges

theorem overlapData_of_glue {T T₁ T₂ : FTree b}
    (G : GlueData T T₁ T₂) : OverlapData T T₁ T₂ :=
  ⟨G.verts_iff, G.edges_iff⟩

def sharedEdges (T₁ T₂ : FTree b) : List (Word.Edge (Child b)) :=
  filterL (fun e => memB e T₂.edges) T₁.edges

theorem sharedEdges_mem_iff (T₁ T₂ : FTree b) (e : Word.Edge (Child b)) :
    InL e (sharedEdges T₁ T₂) ↔ InL e T₁.edges ∧ InL e T₂.edges := by
  unfold sharedEdges
  rw [inL_filterL_iff]
  constructor
  · intro h
    exact ⟨h.1, (memB_iff e T₂.edges).mp h.2⟩
  · intro h
    exact ⟨h.1, (memB_iff e T₂.edges).mpr h.2⟩

theorem sharedEdges_nodup (T₁ T₂ : FTree b) : NodupL (sharedEdges T₁ T₂) :=
  nodup_filterL _ (edges_nodup T₁)

theorem sharedEdges_empty_of_glue {T T₁ T₂ : FTree b}
    (G : GlueData T T₁ T₂) (e : Word.Edge (Child b)) :
    ¬ InL e (sharedEdges T₁ T₂) := by
  intro he
  obtain ⟨h₁, h₂⟩ := (sharedEdges_mem_iff T₁ T₂ e).mp he
  exact G.edges_disj e h₁ h₂

end FTree

variable {b : TreeN}

theorem sumL_filter_partition {α : Type} (p : α → Bool)
    (l : List α) (F : α → QStar) :
    sumL (filterL p l) F + sumL (filterL (fun x => !(p x)) l) F = sumL l F := by
  induction l with
  | nil =>
    change (𝟘 : QStar) + 𝟘 = 𝟘
    exact add_zero 𝟘
  | cons a l ih =>
    cases hp : p a with
    | true =>
      simp only [filterL, hp]
      change (F a + sumL (filterL p l) F) +
          sumL (filterL (fun x => !(p x)) l) F = F a + sumL l F
      rw [add_assoc, ih]
    | false =>
      simp only [filterL, hp]
      change sumL (filterL p l) F +
          (F a + sumL (filterL (fun x => !(p x)) l) F) = F a + sumL l F
      rw [add_left_comm, ih]

namespace FTree

variable {b : TreeN}

theorem sumL_edges_overlap {T T₁ T₂ : FTree b}
    (G : OverlapData T T₁ T₂) (F : Word.Edge (Child b) → QStar) :
    sumL T.edges F + sumL (sharedEdges T₁ T₂) F =
      sumL T₁.edges F + sumL T₂.edges F := by
  let fresh := filterL (fun e => !(memB e T₁.edges)) T₂.edges
  let common := filterL (fun e => memB e T₁.edges) T₂.edges
  have hFresh : NodupL fresh := nodup_filterL _ (edges_nodup T₂)
  have hCommon : NodupL common := nodup_filterL _ (edges_nodup T₂)
  have hDisj : ∀ e, InL e T₁.edges → ¬ InL e fresh := by
    intro e he hnew
    have hp := ((inL_filterL_iff (fun e => !(memB e T₁.edges)) e T₂.edges).mp hnew).2
    have hm := memB_true he
    rw [hm] at hp
    exact nomatch hp
  have hApp : NodupL (appL T₁.edges fresh) :=
    nodup_appL (edges_nodup T₁) hFresh hDisj
  have hUnion : ∀ e, InL e T.edges ↔ InL e (appL T₁.edges fresh) := by
    intro e
    constructor
    · intro he
      cases (G.edges_iff e).mp he with
      | inl h₁ => exact inL_appL_left _ h₁
      | inr h₂ =>
        cases hm : memB e T₁.edges with
        | true =>
          exact inL_appL_left _ ((memB_iff e T₁.edges).mp hm)
        | false =>
          apply inL_appL_right _
          exact (inL_filterL_iff (fun t => !(memB t T₁.edges)) e T₂.edges).mpr
            ⟨h₂, by rw [hm]; rfl⟩
    · intro he
      cases inL_appL_cases _ _ he with
      | inl h₁ => exact (G.edges_iff e).mpr (Or.inl h₁)
      | inr h₂ =>
        exact (G.edges_iff e).mpr (Or.inr
          ((inL_filterL_iff (fun t => !(memB t T₁.edges)) e T₂.edges).mp h₂).1)
  have hUnionSum : sumL T.edges F = sumL T₁.edges F + sumL fresh F := by
    calc
      sumL T.edges F = sumL (appL T₁.edges fresh) F :=
        sumL_perm (edges_nodup T) hApp hUnion F
      _ = sumL T₁.edges F + sumL fresh F := sumL_appL _ _ F
  have hShared : ∀ e, InL e (sharedEdges T₁ T₂) ↔ InL e common := by
    intro e
    rw [sharedEdges_mem_iff T₁ T₂ e, inL_filterL_iff]
    constructor
    · intro h
      exact ⟨h.2, memB_true h.1⟩
    · intro h
      exact ⟨(memB_iff e T₁.edges).mp h.2, h.1⟩
  have hSharedSum : sumL (sharedEdges T₁ T₂) F = sumL common F :=
    sumL_perm (sharedEdges_nodup T₁ T₂) hCommon hShared F
  have hSplit : sumL common F + sumL fresh F = sumL T₂.edges F :=
    sumL_filter_partition (fun e => memB e T₁.edges) T₂.edges F
  calc
    sumL T.edges F + sumL (sharedEdges T₁ T₂) F =
        (sumL T₁.edges F + sumL fresh F) + sumL common F := by
          rw [hUnionSum, hSharedSum]
    _ = sumL T₁.edges F + (sumL common F + sumL fresh F) := by
          rw [add_assoc, add_comm (sumL fresh F) (sumL common F)]
    _ = sumL T₁.edges F + sumL T₂.edges F := by rw [hSplit]

theorem lapT_overlap {T T₁ T₂ : FTree b}
    (G : OverlapData T T₁ T₂) (x y : Word (Child b)) :
    lapT T x y +
      sumL (sharedEdges T₁ T₂) (fun e => conductance * (inc e x * inc e y)) =
    lapT T₁ x y + lapT T₂ x y :=
  sumL_edges_overlap G _

theorem energyT_overlap {T T₁ T₂ : FTree b}
    (G : OverlapData T T₁ T₂) (U : Word (Child b) → QStar) :
    energyT T U +
      sumL (sharedEdges T₁ T₂) (fun e => dE e U * dE e U) =
    energyT T₁ U + energyT T₂ U :=
  sumL_edges_overlap G _

end FTree

namespace Rootless

variable {b : TreeN}

theorem liftFTreeSucc_OverlapData {T T₁ T₂ : FTree b}
    (G : FTree.OverlapData T T₁ T₂) :
    FTree.OverlapData (liftFTreeSucc T) (liftFTreeSucc T₁) (liftFTreeSucc T₂) := by
  refine ⟨?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨u, hu, eq⟩ := inL_mapL_inv hz
      cases (G.verts_iff u).mp hu with
      | inl h₁ =>
        apply Or.inl
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc h₁
      | inr h₂ =>
        apply Or.inr
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc h₂
    · intro hz
      cases hz with
      | inl h₁ =>
        obtain ⟨u, hu, eq⟩ := inL_mapL_inv h₁
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc ((G.verts_iff u).mpr (Or.inl hu))
      | inr h₂ =>
        obtain ⟨u, hu, eq⟩ := inL_mapL_inv h₂
        rw [eq]
        exact inL_mapL ArityEmbedding.wordSucc ((G.verts_iff u).mpr (Or.inr hu))
  · intro e
    constructor
    · intro he
      obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T e he
      rw [← eq]
      cases (G.edges_iff e₀).mp he₀ with
      | inl h₁ => exact Or.inl ((liftFTreeSucc_edge_iff T₁ e₀).mpr h₁)
      | inr h₂ => exact Or.inr ((liftFTreeSucc_edge_iff T₂ e₀).mpr h₂)
    · intro he
      cases he with
      | inl h₁ =>
        obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T₁ e h₁
        rw [← eq]
        exact (liftFTreeSucc_edge_iff T e₀).mpr ((G.edges_iff e₀).mpr (Or.inl he₀))
      | inr h₂ =>
        obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T₂ e h₂
        rw [← eq]
        exact (liftFTreeSucc_edge_iff T e₀).mpr ((G.edges_iff e₀).mpr (Or.inr he₀))

theorem liftFTreeSucc_sharedEdges_iff (T₁ T₂ : FTree b)
    (e : Word.Edge (Child b)) :
    InL (ArityEmbedding.edgeSucc e) (FTree.sharedEdges (liftFTreeSucc T₁) (liftFTreeSucc T₂)) ↔
      InL e (FTree.sharedEdges T₁ T₂) := by
  rw [FTree.sharedEdges_mem_iff, FTree.sharedEdges_mem_iff,
    liftFTreeSucc_edge_iff, liftFTreeSucc_edge_iff]

theorem liftFTreeSucc_sharedEdges_no_new (T₁ T₂ : FTree b)
    (e : Word.Edge (Child (TreeN.succ b)))
    (he : InL e (FTree.sharedEdges (liftFTreeSucc T₁) (liftFTreeSucc T₂))) :
    ∃ e₀ : Word.Edge (Child b),
      InL e₀ (FTree.sharedEdges T₁ T₂) ∧ ArityEmbedding.edgeSucc e₀ = e := by
  have hs := (FTree.sharedEdges_mem_iff (liftFTreeSucc T₁) (liftFTreeSucc T₂) e).mp he
  obtain ⟨e₀, he₀, eq⟩ := liftFTreeSucc_edges_no_new T₁ e hs.1
  have he₂ : InL (ArityEmbedding.edgeSucc e₀) (liftFTreeSucc T₂).edges := by
    rw [eq]
    exact hs.2
  exact ⟨e₀, (FTree.sharedEdges_mem_iff T₁ T₂ e₀).mpr
    ⟨he₀, (liftFTreeSucc_edge_iff T₂ e₀).mp he₂⟩, eq⟩

end Rootless
end LocalStar


