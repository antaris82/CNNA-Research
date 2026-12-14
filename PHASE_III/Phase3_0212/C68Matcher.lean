import Phase3_0212.C68Drain
import Phase3_0212.C68Selector
-- CL-68 (claim 22f59348047648a5a1f1d8d9f9acc767): accepted candidate C68Matcher.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField ListOps
open TreeN (PathLE PathLT)

namespace LocalStar.SComplex
open FTree Ground Energy
variable {b : TreeN}
local notation "W" => Word (Child b)
local notation "ℓ" => LocalStar.countL

structure C68Matching (L R : List (C68Mass b)) (ls : List (C68Packet b)) : Prop where
  nonneg : ∀ t, InL t ls → 𝟘 ≤ t.mass
  src_old : ∀ t, InL t ls → ∃ x, InL x L ∧ x.vertex = t.src
  dst_old : ∀ t, InL t ls → ∃ y, InL y R ∧ y.vertex = t.dst
  source : ∀ v, c68Marginal C68Packet.src ls v = c68Load L (fun x => pt x v)
  target : ∀ v, c68Marginal C68Packet.dst ls v = c68Load R (fun x => pt x v)
  noCounterflow : c68NoCounterflow ls

theorem c68_empty_matches : C68Matching ([] : List (C68Mass b)) [] [] where
  nonneg := fun _ h => h.elim
  src_old := fun _ h => h.elim
  dst_old := fun _ h => h.elim
  source := fun _ => rfl
  target := fun _ => rfl
  noCounterflow := fun _ => Or.inl (fun _ h => h.elim)

theorem c68_load_total_zero {L : List (C68Mass b)} (h : c68Load L (fun _ => 𝟙) = 𝟘) : L = [] := by
  by_cases hn : L = []
  · exact hn
  · have hp := c68_load_total_pos L hn
    rw [h] at hp
    exact (TOField.lt_irrefl _ hp).elim

private theorem c68_neg_nonpos (w : QStar) (hw : 𝟘 ≤ w) : -w ≤ 𝟘 := by
  change Nonneg (𝟘 + -(-w))
  rw [zero_add,neg_neg]
  exact nonneg_of_zero_le hw

theorem c68_tail_no_counterflow {L R : List (C68Mass b)} {ls : List (C68Packet b)}
    {x y : W} {w : QStar} (hw : 𝟘 ≤ w) (r : C68Matching L R ls)
    (hy : ∀ e, c68Desc e x → ¬ c68Desc e y → ∀ t, InL t R → ¬ c68Desc e t.vertex)
    (hx : ∀ e, c68Desc e y → ¬ c68Desc e x → ∀ t, InL t L → ¬ c68Desc e t.vertex) :
    c68NoCounterflow (⟨x,y,w⟩::ls) := by
  intro e
  letI (u : W) : Decidable (InL e (sufs u)) :=
    decidable_of_iff (memB e (sufs u) = true) (memB_iff e (sufs u))
  by_cases hs : InL e (sufs x)
  · by_cases ht : InL e (sufs y)
    · have he : c68Signed (⟨x,y,w⟩ : C68Packet b) e = 𝟘 := by
        change w * (ecoord x e + -ecoord y e) = _
        rw [ecoord_mem hs,ecoord_mem ht,add_neg_cancel,mul_zero]
      rcases r.noCounterflow e with h | h
      · exact Or.inl (fun t ht => ht.elim (fun h => h.symm ▸ (he.symm ▸ le_refl _)) (h t))
      · exact Or.inr (fun t ht => ht.elim (fun h => h.symm ▸ (he.symm ▸ le_refl _)) (h t))
    · have hu : c68Desc e x := ((mem_sufs e x).mp hs).2
      have hv : ¬ c68Desc e y := fun h => ht ((mem_sufs e y).mpr ⟨((mem_sufs e x).mp hs).1,h⟩)
      apply Or.inl
      intro t hm
      rcases hm with he | hm
      · subst t
        change 𝟘 ≤ w * (ecoord x e + -ecoord y e)
        rw [ecoord_mem hs,ecoord_not_mem ht,neg_zero,add_zero,mul_one]
        exact hw
      · obtain ⟨v,hv',he⟩ := r.dst_old t hm
        have hn : ecoord t.dst e = 𝟘 := ecoord_not_mem (fun h => hy e hu hv v hv'
          (he.symm ▸ ((mem_sufs e t.dst).mp h).2))
        rw [c68Signed,hn,neg_zero,add_zero]
        exact mul_nonneg (r.nonneg t hm) (ind_nonneg _)
  · by_cases ht : InL e (sufs y)
    · have hv : c68Desc e y := ((mem_sufs e y).mp ht).2
      have hu : ¬ c68Desc e x := fun h => hs ((mem_sufs e x).mpr ⟨((mem_sufs e y).mp ht).1,h⟩)
      apply Or.inr
      intro t hm
      rcases hm with he | hm
      · subst t
        change w * (ecoord x e + -ecoord y e) ≤ 𝟘
        rw [ecoord_not_mem hs,ecoord_mem ht,zero_add,mul_neg,mul_one]
        exact c68_neg_nonpos _ hw
      · obtain ⟨v,hv',he⟩ := r.src_old t hm
        have hn : ecoord t.src e = 𝟘 := ecoord_not_mem (fun h => hx e hv hu v hv'
          (he.symm ▸ ((mem_sufs e t.src).mp h).2))
        rw [c68Signed,hn,zero_add,mul_neg]
        exact c68_neg_nonpos _ (mul_nonneg (r.nonneg t hm) (ind_nonneg _))
    · have he : c68Signed (⟨x,y,w⟩ : C68Packet b) e = 𝟘 := by
        change w * (ecoord x e + -ecoord y e) = _
        rw [ecoord_not_mem hs,ecoord_not_mem ht,add_neg_cancel,mul_zero]
      rcases r.noCounterflow e with h | h
      · exact Or.inl (fun t ht => ht.elim (fun h => h.symm ▸ (he.symm ▸ le_refl _)) (h t))
      · exact Or.inr (fun t ht => ht.elim (fun h => h.symm ▸ (he.symm ▸ le_refl _)) (h t))


def c68Solve : TreeN → List (C68Mass b) → List (C68Mass b) → List (C68Packet b)
  | [],_,_ => []
  | _::fuel,L,R =>
    match c68Choose L R with
    | none => []
    | some (x,y) =>
      let w := c68Minimum x.atom.mass y.atom.mass
      ⟨x.atom.vertex,y.atom.vertex,w⟩ ::
        c68Solve fuel (c68Drain x.pre x.atom x.suf w) (c68Drain y.pre y.atom y.suf w)

theorem c68_solve_nil (fuel : TreeN) : c68Solve (b := b) fuel [] [] = [] := by
  cases fuel <;> rfl

theorem c68_match_with_fuel (fuel : TreeN) (L R : List (C68Mass b))
    (hfuel : PathLE (ℓ L + ℓ R) fuel)
    (htotal : c68Load L (fun _ => 𝟙) = c68Load R (fun _ => 𝟙)) :
    C68Matching L R (c68Solve fuel L R) := by
  induction fuel generalizing L R with
  | nil =>
    cases L with
    | nil =>
      have hr := c68_load_total_zero htotal.symm
      subst R
      rw [c68_solve_nil]; exact c68_empty_matches
    | cons x L => cases hfuel
  | cons c fuel ih =>
    cases c
    by_cases hL : L = []
    · subst L
      have hr := c68_load_total_zero htotal.symm
      subst R
      rw [c68_solve_nil]; exact c68_empty_matches
    by_cases hR : R = []
    · subst R
      have hl := c68_load_total_zero htotal
      subst L
      rw [c68_solve_nil]; exact c68_empty_matches
    obtain ⟨sx,sy,hchoose,hRight,hLeft⟩ := c68_choose_correct L R hL hR
    have hx := c68_slot_mem sx
    have hy := c68_slot_mem sy
    obtain ⟨a,x,z,ha⟩ := sx
    obtain ⟨d,y,k,hk⟩ := sy
    subst L
    subst R
    let w := c68Minimum x.mass y.mass
    let L' := c68Drain a x z w
    let R' := c68Drain d y k w
    obtain ⟨hw,hxw,hyw,hsmall⟩ := c68_minimum_spec x.mass y.mass x.pos y.pos
    have hbound : PathLT (ℓ L' + ℓ R') (ℓ (appL a (x::z)) + ℓ (appL d (y::k))) := by
      rcases hsmall with hs | hs
      · have hl : PathLT (ℓ L') (ℓ (appL a (x::z))) := by
          change PathLT (ℓ (c68Drain a x z w)) _
          rw [show w = x.mass from hs]
          exact c68_drain_strict_count a x z
        exact TreeN.lt_of_lt_of_le (TreeN.add_lt_add_right _ hl)
          (TreeN.add_le_add_left _ (c68_drain_count d y k w))
      · have hr : PathLT (ℓ R') (ℓ (appL d (y::k))) := by
          change PathLT (ℓ (c68Drain d y k w)) _
          rw [show w = y.mass from hs]
          exact c68_drain_strict_count d y k
        exact TreeN.lt_of_le_of_lt (TreeN.add_le_add_right _ (c68_drain_count a x z w))
          (TreeN.add_lt_add_left _ hr)
    have hrem : c68Load L' (fun _ => 𝟙) = c68Load R' (fun _ => 𝟙) := by
      have sx := c68_drain_load a x z w hxw (fun _ => 𝟙)
      have sy := c68_drain_load d y k w hyw (fun _ => 𝟙)
      change w*𝟙 + c68Load L' _ = _ at sx
      change w*𝟙 + c68Load R' _ = _ at sy
      exact add_left_cancel (sx.trans (htotal.trans sy.symm))
    let ls := c68Solve fuel L' R'
    have r : C68Matching L' R' ls := ih L' R' (TreeN.le_of_lt_succ (TreeN.lt_of_lt_of_le hbound hfuel)) hrem
    rw [c68Solve,hchoose]
    change C68Matching _ _ (⟨x.vertex,y.vertex,w⟩::ls)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro t hm
      exact hm.elim (fun he => he.symm ▸ le_of_lt hw) (r.nonneg t)
    · intro t hm
      rcases hm with rfl | hm
      · exact ⟨x,hx,rfl⟩
      · obtain ⟨u,hu,he⟩ := r.src_old t hm
        obtain ⟨v,hv,he'⟩ := c68_drain_old_vertex a x z w u hu
        exact ⟨v,hv,he'.trans he⟩
    · intro t hm
      rcases hm with rfl | hm
      · exact ⟨y,hy,rfl⟩
      · obtain ⟨u,hu,he⟩ := r.dst_old t hm
        obtain ⟨v,hv,he'⟩ := c68_drain_old_vertex d y k w u hu
        exact ⟨v,hv,he'.trans he⟩
    · intro v
      change w * pt x.vertex v + c68Marginal C68Packet.src ls v = _
      rw [r.source]
      exact c68_drain_load a x z w hxw (fun u => pt u v)
    · intro v
      change w * pt y.vertex v + c68Marginal C68Packet.dst ls v = _
      rw [r.target]
      exact c68_drain_load d y k w hyw (fun u => pt u v)
    · apply c68_tail_no_counterflow (le_of_lt hw) r
      · intro e he hf t ht hte
        obtain ⟨v,hv,hh⟩ := c68_drain_old_vertex d y k w t ht
        exact hRight e he hf v hv (hh.symm ▸ hte)
      · intro e he hf t ht hte
        obtain ⟨v,hv,hh⟩ := c68_drain_old_vertex a x z w t ht
        exact hLeft e he hf v hv (hh.symm ▸ hte)

end LocalStar.SComplex

