module

public import LocalStar.TreeSchur

@[expose] public section

/-!
# Task 03 — D11. Compatible block composition of finite addressed subtrees

Three finite addressed subtrees `T`, `T₁`, `T₂` of the same ambient word tree with

* `GlueData T T₁ T₂`: the vertices of `T` are exactly those of `T₁` or `T₂`; every edge of `T` is an
  edge of `T₁` or of `T₂`, and conversely; no edge is shared by `T₁` and `T₂`.
  The **interface** is the set of common vertices `V₁ ∩ V₂`.

Results:

* `lapT_glue`, `energyT_glue`, `actT_glue` — local edge energies and Kirchhoff operators add, with
  no double-counted edge.
* `dtnMat_glue` — for a terminal set `S` that **retains the interface** (every common vertex is
  a terminal) and meets both blocks, the DtN response of the union is the sum of the two block
  responses, all on the common ambient carrier.
* `glue_reduce` — **reduce each block keeping the interface, assemble, then eliminate the
  remaining interface vertices** (those not in the final terminal set `B`, in any duplicate-free
  order): the result is the direct DtN response `Λ_B` of the union.
* `glue_reduce_schur` — the same statement with every reduction performed by actual Schur
  elimination schedules (block schedules, then interface schedule, versus a direct schedule).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-- Compatibility data for gluing two blocks into a union tree. -/
structure GlueData (T T₁ T₂ : FTree b) : Prop where
  verts_iff : ∀ x, InL x T.verts ↔ InL x T₁.verts ∨ InL x T₂.verts
  edges_iff : ∀ e, InL e T.edges ↔ InL e T₁.edges ∨ InL e T₂.edges
  edges_disj : ∀ e, InL e T₁.edges → ¬ InL e T₂.edges

/-- Sums over the edges of the union split over the two blocks (each edge once). -/
theorem sumL_edges_glue {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) (F : Word.Edge (Child b) → QStar) :
    sumL T.edges F = sumL T₁.edges F + sumL T₂.edges F := by
  rw [← sumL_appL]
  refine sumL_perm (edges_nodup T)
    (nodup_appL_of_disj _ _ (edges_nodup T₁) (edges_nodup T₂) (fun e h1 h2 => G.edges_disj e h1 h2))
    (fun e => ⟨fun h => ?_, fun h => ?_⟩) F
  · cases (G.edges_iff e).mp h with
    | inl h1 => exact inL_appL_left _ h1
    | inr h2 => exact inL_appL_right _ h2
  · exact (G.edges_iff e).mpr (inL_appL_cases _ _ h)

/-- **Kirchhoff operators add** on the common ambient carrier. -/
theorem lapT_glue {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) (x y : Word (Child b)) :
    lapT T x y = lapT T₁ x y + lapT T₂ x y :=
  sumL_edges_glue G _

/-- **Edge energies add**, with no double-counted edge. -/
theorem energyT_glue {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) (U : Word (Child b) → QStar) :
    energyT T U = energyT T₁ U + energyT T₂ U :=
  sumL_edges_glue G _

theorem block_sub {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) :
    (∀ x, InL x T₁.verts → InL x T.verts) ∧ (∀ x, InL x T₂.verts → InL x T.verts) :=
  ⟨fun x h => (G.verts_iff x).mpr (Or.inl h), fun x h => (G.verts_iff x).mpr (Or.inr h)⟩

/-- A block's Kirchhoff action may be summed over the vertices of the union. -/
theorem actT_block (T T' : FTree b) (hsub : ∀ x, InL x T'.verts → InL x T.verts)
    (U : Word (Child b) → QStar) (x : Word (Child b)) :
    actT T' U x = sumL T.verts (fun y => lapT T' x y * U y) :=
  sumL_sub_carrier T'.nodup T.nodup hsub (fun y _ hn => by rw [lapT_out_right T' x hn, zero_mul])

/-- **Kirchhoff currents add** at every address. -/
theorem actT_glue {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) (U : Word (Child b) → QStar)
    (x : Word (Child b)) : actT T U x = actT T₁ U x + actT T₂ U x := by
  rw [actT_block T T₁ (block_sub G).1, actT_block T T₂ (block_sub G).2, ← sumL_add]
  exact sumL_congr fun y _ => by rw [lapT_glue G, right_distrib]

/-- The restriction of a harmonic extension on the union to a block is harmonic for that block,
provided the terminal set retains the interface. -/
theorem harm_block {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {S : Word (Child b) → Bool}
    (hX : ∀ x, InL x T₁.verts → InL x T₂.verts → S x = true) (hS : BNonempty T S)
    (f : Word (Child b) → QStar) :
    IsHarm T₁ S f (harm T S f) ∧ IsHarm T₂ S f (harm T S f) := by
  have hs := harm_spec T hS f
  refine ⟨⟨fun x hx hb => hs.1 x ((block_sub G).1 x hx) hb, fun x hx hb => ?_⟩,
    ⟨fun x hx hb => hs.1 x ((block_sub G).2 x hx) hb, fun x hx hb => ?_⟩⟩
  · have hx2 : ¬ InL x T₂.verts := fun h => by rw [hX x hx h] at hb; exact nomatch hb
    have h := hs.2 x ((block_sub G).1 x hx) hb
    rw [actT_glue G, actT_out T₂ _ hx2, add_zero] at h
    exact h
  · have hx1 : ¬ InL x T₁.verts := fun h => by rw [hX x h hx] at hb; exact nomatch hb
    have h := hs.2 x ((block_sub G).2 x hx) hb
    rw [actT_glue G, actT_out T₁ _ hx1, zero_add] at h
    exact h

/-- **DtN gluing**: for a terminal set retaining the interface and meeting both blocks, the
response of the union is the sum of the block responses (common ambient carrier). -/
theorem dtnMat_glue {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {S : Word (Child b) → Bool}
    (hX : ∀ x, InL x T₁.verts → InL x T₂.verts → S x = true)
    (hS₁ : BNonempty T₁ S) (hS₂ : BNonempty T₂ S) (x y : Word (Child b)) :
    dtnMat T S x y = dtnMat T₁ S x y + dtnMat T₂ S x y := by
  have hS : BNonempty T S := match hS₁ with | ⟨g, hg, hgB⟩ => ⟨g, (block_sub G).1 g hg, hgB⟩
  obtain ⟨h1, h2⟩ := harm_block G hX hS (pt y)
  show actT T (harm T S (pt y)) x = _
  rw [actT_glue G, ← dtn_eq_of_harm T₁ hS₁ h1, ← dtn_eq_of_harm T₂ hS₂ h2]
  rfl

/-- **Block composition theorem.**  Let `B` be the final terminal set (nonempty on the union),
let the interface `V₁ ∩ V₂` be nonempty, and let `l` enumerate, without repetition, exactly the
interface vertices that are not final terminals.  Reduce each block to the terminals
`S = B ∪ l` (which retain the whole interface), add the two block responses on the common
carrier, and Schur-eliminate `l`: the result is the direct DtN response `Λ_B` of the union. -/
theorem glue_reduce {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {B : Word (Child b) → Bool}
    (hB : BNonempty T B) (hX : ∃ x, InL x T₁.verts ∧ InL x T₂.verts)
    {l : List (Word (Child b))} (hnd : NodupL l)
    (hl : ∀ x, InL x l ↔ (InL x T₁.verts ∧ InL x T₂.verts ∧ B x = false)) (x y : Word (Child b)) :
    schurSeq (fun u w => dtnMat T₁ (addL B l) u w + dtnMat T₂ (addL B l) u w) l x y =
      dtnMat T B x y := by
  have hret : ∀ z, InL z T₁.verts → InL z T₂.verts → addL B l z = true := fun z h1 h2 => by
    show (B z || memB z l) = true
    cases hb : B z with
    | true => rfl
    | false => rw [memB_true ((hl z).mpr ⟨h1, h2, hb⟩)]; rfl
  obtain ⟨z, hz1, hz2⟩ := hX
  rw [schurSeq_congr l (K' := dtnMat T (addL B l))
    (fun u w => (dtnMat_glue G hret ⟨z, hz1, hret z hz1 hz2⟩ ⟨z, hz2, hret z hz1 hz2⟩ u w).symm)]
  exact schurSeq_dtn T l B hnd (fun v hv => by
    obtain ⟨h1, _, h3⟩ := (hl v).mp hv
    exact ⟨(block_sub G).1 v h1, h3⟩) hB x y

/-- **Block composition with explicit Schur schedules**: block-wise elimination (schedules
`l₁`, `l₂` of the block interiors relative to `S = B ∪ l`), assembly, and elimination of the
remaining interface `l` agree with any direct elimination schedule `l₀` of the union. -/
theorem glue_reduce_schur {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {B : Word (Child b) → Bool}
    (hB : BNonempty T B) (hX : ∃ x, InL x T₁.verts ∧ InL x T₂.verts)
    {l : List (Word (Child b))} (hnd : NodupL l)
    (hl : ∀ x, InL x l ↔ (InL x T₁.verts ∧ InL x T₂.verts ∧ B x = false))
    {l₁ l₂ l₀ : List (Word (Child b))} (h₁ : ValidSchedule T₁ (addL B l) l₁)
    (h₂ : ValidSchedule T₂ (addL B l) l₂) (h₀ : ValidSchedule T B l₀) (x y : Word (Child b)) :
    schurSeq (fun u w => schurSeq (lapT T₁) l₁ u w + schurSeq (lapT T₂) l₂ u w) l x y =
      schurSeq (lapT T) l₀ x y := by
  have hret : ∀ z, InL z T₁.verts → InL z T₂.verts → addL B l z = true := fun z h1 h2 => by
    show (B z || memB z l) = true
    cases hb : B z with
    | true => rfl
    | false => rw [memB_true ((hl z).mpr ⟨h1, h2, hb⟩)]; rfl
  obtain ⟨z, hz1, hz2⟩ := hX
  rw [schur_eq_dtn T hB h₀, schurSeq_congr l (K' := fun u w => dtnMat T₁ (addL B l) u w +
    dtnMat T₂ (addL B l) u w) (fun u w => by
      rw [schur_eq_dtn T₁ ⟨z, hz1, hret z hz1 hz2⟩ h₁, schur_eq_dtn T₂ ⟨z, hz2, hret z hz1 hz2⟩ h₂])]
  exact glue_reduce G hB ⟨z, hz1, hz2⟩ hnd hl x y

end FTree

end LocalStar
end
