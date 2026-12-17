import Bridge.ReflectionNoWord.ShallowParitySum
import Bridge.ReflectionNoWord.FiniteCoreDet
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/ActualOrientationObstruction.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.ActualOrientationObstruction.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation Module

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "A" => OmegaHaarAnchorIndex
local notation "V" => RealCore

def rowTail (p : N) (H : ℤ) (a : A) : EndR (V p) :=
    ((frontierList a.root a.b (frontierDepth H a)).map (normalSign p)).prod

def letterRows (p : N) (H : ℤ) (w : List A) : List (EndR (V p) × EndR (V p)) :=
    w.map fun a => (rowTail p H a, rowShallow p H a)

private theorem row_eq_normal (p : N) (H : ℤ) (a : A) :
        rowTail p H a * posSign (rowShallow p H a) = normalSign p a :=
    (normalized_original_cut_factor p a.root a.b (frontierDepth H a)).symm

theorem product_rows_original (p : N) (H : ℤ) (w : List A) :
        ((letterRows p H w).map fun (k : EndR (V p) × EndR (V p)) =>
            k.1 * posSign k.2).prod = (w.map (normalSign p)).prod := by
    simp only [letterRows, List.map_map, Function.comp_def, row_eq_normal]

private theorem product_rows_tail_aux (p : N) (H : ℤ) (w : List A) :
        ((letterRows p H w).map Prod.fst).prod =
            ((w.flatMap (fun a => frontierList a.root a.b (frontierDepth H a))).map
                (normalSign p)).prod := by
    induction w with
    | nil => rfl
    | cons a w ih =>
        simp only [letterRows, List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
            List.prod_append, rowTail] at ih ⊢
        rw [ih]

theorem product_rows_tail (p : N) (w : List A) :
        ((letterRows p (commonHeight w) w).map Prod.fst).prod =
            ((wordFrontier w).map (normalSign p)).prod :=
    product_rows_tail_aux p (commonHeight w) w

private theorem finite_row_shallow (p : N) (H : ℤ) (a : A) :
        FiniteDimensional ℝ (LinearMap.range (rowShallow p H a)) := by
    unfold rowShallow
    rw [rebased_shallow_range, shallow_cut_range a.root a.b _
        (Child.first (TreeN.zero_lt_succ (TreeN.succ a.b)))]
    infer_instance

private theorem includes_row_frontier (w : List A) (a : A) (ha : a ∈ w) (t : A)
        (ht : t ∈ frontierList a.root a.b (frontierDepth (commonHeight w) a)) :
        t ∈ wordFrontier w :=
    List.mem_flatMap.mpr ⟨a,ha,ht⟩

private theorem star_projection_range_eq (p : N) (v : V p) :
        LinearMap.range ((ℝ ∙ v).starProjection.toLinearMap) =
            ℝ ∙ v := by
    exact (ℝ ∙ v).range_starProjection

theorem normalized_word_not_line (p : N) (w : List A) (he : Even w.length)
        (v : V p) (hv : v ≠ 0) :
        (w.map (normalSign p)).prod ≠ posSign ((ℝ ∙ v).starProjection.toLinearMap) := by
    classical
    intro heq
    let H := commonHeight w
    let l := letterRows p H w
    let L := (wordFrontier w).map (normalSign p)
    let P : EndR (V p) := (ℝ ∙ v).starProjection.toLinearMap
    let : ∀ a, FiniteDimensional ℝ (LinearMap.range (rowShallow p H a)) := finite_row_shallow p H
    let F₀ := (ℝ ∙ v) ⊔ w.toFinset.sup (fun a => LinearMap.range (rowShallow p H a))
    let F := saturate L F₀
    let : FiniteDimensional ℝ F₀ := inferInstanceAs (FiniteDimensional ℝ
        ↥((ℝ ∙ v) ⊔ w.toFinset.sup (fun a => LinearMap.range (rowShallow p H a))))
    let : FiniteDimensional ℝ F := saturate_finite L F₀
    have hF := le_saturate L F₀
    have hLine : LinearMap.range P ≤ F := by
        change LinearMap.range ((ℝ ∙ v).starProjection.toLinearMap) ≤ F
        rw [star_projection_range_eq]
        exact le_sup_left.trans hF
    have hRow (a : A) (ha : a ∈ w) : LinearMap.range (rowShallow p H a) ≤ F := by
        have hle : LinearMap.range (rowShallow p H a) ≤
                w.toFinset.sup (fun a => LinearMap.range (rowShallow p H a)) :=
            Finset.le_sup (f := fun a => LinearMap.range (rowShallow p H a)) (List.mem_toFinset.mpr ha)
        exact hle.trans (le_sup_right.trans hF)
    have hSign : ∀ t ∈ L, Keeps F t := by
        apply saturate_invariant L F₀
        · intro t ht x
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
          exact congrArg (fun T : EndR (V p) => T x) (normal_sign_involution p a)
        · intro t ht s hs x
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
          exact congrArg (fun T : EndR (V p) => T x) (normal_sign_commute p a b
              ((word_frontier_height w a ha).trans (word_frontier_height w b hb).symm)).eq
    have hSignPerp : ∀ t ∈ L, Keeps Fᗮ t := by
        intro t ht
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
        exact keeps_perp F _ (pos_sign_symmetric _ (actual_cut_symmetric p a)) (hSign _ ht)
    have rowKeep {K : Submodule ℝ (V p)} (hK : ∀ t ∈ L, Keeps K t) (a : A) (ha : a ∈ w) :
            Keeps K (rowTail p H a) := by
        apply keeps_prod
        intro s hs
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
        exact hK _ (List.mem_map.mpr ⟨t,includes_row_frontier w a ha t ht,rfl⟩)
    have target_proj : P.IsSymmetricProjection := (ℝ ∙ v).isSymmetricProjection_starProjection
    have hfix : ∀ x ∈ Fᗮ, L.prod x = x := by
        intro x hx
        have h := product_factors_eq_on_subspace Fᗮ
            (l.map fun k => (k.1,posSign k.2)) (by
                rintro _ ht
                obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
                obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
                exact rowKeep hSignPerp a ha) (by
                rintro _ ht z hz
                obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
                obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
                exact pos_sign_fixes_perp F _ (actual_shallow_projection_at p a.root a.b _).isSymmetric
                    (hRow a ha) hz) x hx
        simp only [List.map_map, Function.comp_def] at h
        change _ = ((l.map Prod.fst).prod) x at h
        have h' : (w.map (normalSign p)).prod x = L.prod x := by
            rw [← product_rows_original p H w, ← product_rows_tail p w]
            exact h
        rw [← h', heq]
        exact pos_sign_fixes_perp F _ target_proj.isSymmetric hLine hx
    have htail := word_frontier_counts_even p w F (keeps_prod F L hSign) hfix
    have hs := shallow_ranks_even_of_tail_parities p w he htail
    have h1 := word_frontier_product_one p w F (keeps_prod F L hSign) hfix
    have hD := cut_down_split_det F l (by
        rintro _ hh
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
        exact rowKeep hSign a ha) (by
        rintro _ hh
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
        exact ⟨actual_shallow_projection_at p a.root a.b _, hRow a ha⟩)
    change LinearMap.det (cutDown F ((letterRows p H w).map fun (k : EndR (V p) × EndR (V p)) =>
        k.1 * posSign k.2).prod) = _ at hD
    rw [product_rows_original p H w, heq, cut_down_pos_sign,
        pos_sign_det F (cut_down_projection F P target_proj (fun x _ => hLine ⟨x,rfl⟩)),
        cut_down_range_rank F P target_proj hLine] at hD
    have hR : Module.finrank ℝ (LinearMap.range P) = 1 := by
        rw [show LinearMap.range P = ℝ ∙ v from star_projection_range_eq p v, finrank_span_singleton hv]
    have hL : (l.map Prod.fst).prod = 1 := (product_rows_tail p w).trans h1
    have hS : Even (l.map fun k => finrank ℝ (LinearMap.range k.2)).sum := by
        simpa only [l, letterRows, List.map_map, Function.comp_def] using hs
    rw [hR, pow_one, hL, cut_down_one, map_one, hS.neg_pow, one_pow, one_mul] at hD
    norm_num at hD

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.normalized_word_not_line
