import Phase3_0212.C68GreedyGeometry
-- CL-68 (claim 22f59348047648a5a1f1d8d9f9acc767): accepted candidate C68Selector.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField ListOps
open TreeN (PathLE PathLT)

namespace LocalStar.SComplex
variable {b : TreeN}
local notation "W" => Word (Child b)
local notation "ℓ" => LocalStar.countL

def c68Best {ι : Type} (f : ι → TreeN) (g : ι → Bool) : List ι → Option ι
  | [] => none
  | a::as =>
    match c68Best f g as with
    | none => if g a then some a else none
    | some t => if g a && decide (PathLE (f t) (f a)) then some a else some t

theorem c68_best_spec {ι : Type} (f : ι → TreeN) (g : ι → Bool) (L : List ι) :
    match c68Best f g L with
    | none => ∀ x, InL x L → g x ≠ true
    | some t => InL t L ∧ g t = true ∧ ∀ x, InL x L → g x = true → PathLE (f x) (f t) := by
  induction L with
  | nil => exact fun _ h => h.elim
  | cons a L ih =>
    rw [c68Best]
    cases he : c68Best f g L with
    | none =>
      rw [he] at ih
      change ∀ x, InL x L → g x ≠ true at ih
      by_cases hg : g a = true
      · simp only [hg,ite_true]
        refine ⟨Or.inl rfl,trivial,?_⟩
        intro u hu hb
        exact hu.elim (fun h => h.symm ▸ TreeN.le_refl _) (fun h => (ih u h hb).elim)
      · rw [ite_eq_right hg]
        intro u hu hb
        exact hu.elim (fun h => hg (h ▸ hb)) (fun h => ih u h hb)
    | some t =>
      rw [he] at ih
      change InL t L ∧ g t = true ∧ (∀ x, InL x L → g x = true → PathLE (f x) (f t)) at ih
      change match (if (g a && decide (PathLE (f t) (f a))) = true then some a else some t) with
      | none => ∀ x, InL x (a::L) → g x ≠ true
      | some v => InL v (a::L) ∧ g v = true ∧ ∀ x, InL x (a::L) → g x = true → PathLE (f x) (f v)
      by_cases hh : (g a && decide (PathLE (f t) (f a))) = true
      · rw [ite_eq_left hh]
        rw [Bool.and_eq_true] at hh
        obtain ⟨hg,ht⟩ := hh
        refine ⟨Or.inl rfl,hg,?_⟩
        intro u hu hb
        exact hu.elim (fun h => h.symm ▸ TreeN.le_refl _)
          (fun h => TreeN.le_trans (ih.2.2 u h hb) (of_decide_eq_true ht))
      · rw [ite_eq_right hh]
        refine ⟨Or.inr ih.1,ih.2.1,?_⟩
        intro u hu hb
        rcases hu with rfl | hu
        · rcases TreeN.le_or_lt (f u) (f t) with h | h
          · exact h
          · exact (hh (by rw [Bool.and_eq_true]; exact ⟨hb,decide_eq_true (TreeN.le_of_lt h)⟩)).elim
        · exact ih.2.2 u hu hb

structure C68Slot (L : List (C68Mass b)) where
  pre : List (C68Mass b)
  atom : C68Mass b
  suf : List (C68Mass b)
  eq_list : L = appL pre (atom::suf)

theorem c68_slot_mem {L : List (C68Mass b)} (s : C68Slot L) : InL s.atom L := by
  exact (congrArg (InL s.atom) s.eq_list).mpr (inL_appL_right _ (Or.inl rfl))

def c68FindSlot (g : C68Mass b → Bool) : (L : List (C68Mass b)) → Option (C68Slot L)
  | [] => none
  | a::as =>
    if g a then some ⟨[],a,as,rfl⟩
    else (c68FindSlot g as).map (fun s =>
      ⟨a::s.pre,s.atom,s.suf,congrArg (List.cons a) s.eq_list⟩)

theorem c68_find_slot_spec (g : C68Mass b → Bool) (L : List (C68Mass b)) :
    match c68FindSlot g L with
    | none => ∀ x, InL x L → g x ≠ true
    | some t => g t.atom = true := by
  induction L with
  | nil => exact fun _ h => h.elim
  | cons a L ih =>
    rw [c68FindSlot]
    by_cases h : g a = true
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]
      cases he : c68FindSlot g L with
      | none =>
        rw [he] at ih
        intro x hx hh
        exact hx.elim (fun hx => h (hx ▸ hh)) (fun hx => ih x hx hh)
      | some x =>
        rw [he] at ih
        exact ih

def c68Choose (L R : List (C68Mass b)) : Option (C68Slot L × C68Slot R) := do
  let e ← c68Best LocalStar.countL (c68Mixed L R) (c68Stations L)
  let x ← c68FindSlot (fun t => c68DescB e t.vertex) L
  let y ← c68FindSlot (fun t => c68DescB e t.vertex) R
  pure (x,y)

theorem c68_choose_correct (L R : List (C68Mass b)) (hL : L ≠ []) (hR : R ≠ []) :
    ∃ (x : C68Slot L) (y : C68Slot R), c68Choose L R = some (x,y) ∧
      (∀ e, c68Desc e x.atom.vertex → ¬ c68Desc e y.atom.vertex → ∀ t, InL t R → ¬ c68Desc e t.vertex) ∧
      (∀ e, c68Desc e y.atom.vertex → ¬ c68Desc e x.atom.vertex → ∀ t, InL t L → ¬ c68Desc e t.vertex) := by
  have hb := c68_best_spec LocalStar.countL (c68Mixed L R) (c68Stations L)
  cases eq : c68Best LocalStar.countL (c68Mixed L R) (c68Stations L) with
  | none =>
    rw [eq] at hb
    exact (hb [] (Or.inl rfl) (c68_root_mixed L R hL hR)).elim
  | some s =>
    rw [eq] at hb
    obtain ⟨_,hs,hm⟩ := hb
    obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := (c68_mixed_iff _ _ _).mp hs
    have hl := c68_find_slot_spec (fun t => c68DescB s t.vertex) L
    have hr := c68_find_slot_spec (fun t => c68DescB s t.vertex) R
    cases ex : c68FindSlot (fun t => c68DescB s t.vertex) L with
    | none =>
      rw [ex] at hl
      exact (hl u hu ((c68_descB_iff _ _).mpr hu')).elim
    | some x =>
      rw [ex] at hl
      cases ey : c68FindSlot (fun t => c68DescB s t.vertex) R with
      | none =>
        rw [ey] at hr
        exact (hr v hv ((c68_descB_iff _ _).mpr hv')).elim
      | some y =>
        rw [ey] at hr
        have hxs := (c68_descB_iff _ _).mp hl
        have hys := (c68_descB_iff _ _).mp hr
        refine ⟨x,y,?_,?_,?_⟩
        · unfold c68Choose
          rw [eq]
          change (c68FindSlot (fun t => c68DescB s t.vertex) L).bind _ = _
          rw [ex]
          change (c68FindSlot (fun t => c68DescB s t.vertex) R).bind _ = _
          rw [ey]
          rfl
        · intro e he hf t ht hte
          have hh := hm e (c68_station_mem (c68_slot_mem x) he)
            ((c68_mixed_iff _ _ _).mpr ⟨⟨x.atom,c68_slot_mem x,he⟩,⟨t,ht,hte⟩⟩)
          exact TreeN.not_lt_of_le hh (c68_separating_cut_deeper hxs hys he hf)
        · intro e he hf t ht hte
          have hh := hm e (c68_station_mem ht hte)
            ((c68_mixed_iff _ _ _).mpr ⟨⟨t,ht,hte⟩,⟨y.atom,c68_slot_mem y,he⟩⟩)
          exact TreeN.not_lt_of_le hh (c68_separating_cut_deeper hys hxs he hf)

end LocalStar.SComplex

