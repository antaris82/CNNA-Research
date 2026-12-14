import Phase3_0212.C68Transport
-- CL-68 (claim 22f59348047648a5a1f1d8d9f9acc767): accepted candidate C68GreedyGeometry.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField ListOps TreeN
namespace LocalStar.SComplex
open FTree Ground Energy
variable {b : TreeN}
local notation "W" => Word (Child b)

structure C68Mass (b : TreeN) where
  vertex : Word (Child b)
  mass : QStar
  pos : 𝟘 < mass

def c68Desc (e u : W) : Prop := ∃ s : W, u = appL s e

theorem c68_desc_trans {e u v : W} (h : c68Desc e u) (g : c68Desc u v) : c68Desc e v := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨appL t s,(appL_assoc t s e).symm⟩

theorem c68_comparable (l m : W) {e f : W} (h : appL l e = appL m f) :
    c68Desc e f ∨ c68Desc f e := by
  induction l generalizing m with
  | nil => exact Or.inr ⟨m,h⟩
  | cons c l ih =>
    cases m with
    | nil => exact Or.inl ⟨c::l,h.symm⟩
    | cons d m => exact ih m (List.cons.inj h).2

theorem c68_desc_laminar {e f u : W} (he : c68Desc e u) (hf : c68Desc f u) :
    c68Desc e f ∨ c68Desc f e := by
  obtain ⟨l,hl⟩ := he
  obtain ⟨m,hm⟩ := hf
  exact c68_comparable l m (hl.symm.trans hm)

theorem c68_desc_len {e u : W} (h : c68Desc e u) : PathLE (LocalStar.countL e) (LocalStar.countL u) := by
  obtain ⟨s,rfl⟩ := h
  rw [LocalStar.countL_appL,TreeN.add_comm]
  exact TreeN.le_add _ _

theorem c68_desc_len_eq {e u : W} (h : c68Desc e u)
    (d : LocalStar.countL e = LocalStar.countL u) : e = u := by
  obtain ⟨s,rfl⟩ := h
  cases s with
  | nil => rfl
  | cons c s =>
    rw [LocalStar.countL_appL,TreeN.add_comm] at d
    have hh : PathLE (LocalStar.countL e + LocalStar.countL (c::s)) (LocalStar.countL e) := by
      rw [← d]; exact TreeN.le_refl _
    exact (TreeN.not_lt_of_le hh (TreeN.lt_add_succ _ _)).elim

theorem c68_inL_mem {α : Type} (x : α) (l : List α) : InL x l ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨False.elim,List.not_mem_nil⟩
  | cons a l ih =>
    rw [List.mem_cons]
    exact ⟨fun h => h.elim Or.inl (fun h => Or.inr (ih.mp h)),
      fun h => h.elim Or.inl (fun h => Or.inr (ih.mpr h))⟩

def c68DescB (e u : W) : Bool := memB e ([] :: sufs u)

theorem c68_descB_iff (e u : W) : c68DescB e u = true ↔ c68Desc e u := by
  rw [c68DescB,memB_iff]
  constructor
  · intro h
    rcases h with rfl | h
    · exact ⟨u,(appL_nil u).symm⟩
    · exact ((mem_sufs e u).mp h).2
  · intro h
    by_cases hz : e = []
    · exact Or.inl hz
    · exact Or.inr ((mem_sufs e u).mpr ⟨hz,h⟩)

def c68Mixed (L R : List (C68Mass b)) (e : W) : Bool :=
  (L.any (fun t => c68DescB e t.vertex)) && (R.any (fun t => c68DescB e t.vertex))

theorem c68_mixed_iff (L R : List (C68Mass b)) (e : W) :
    c68Mixed L R e = true ↔
      (∃ t, InL t L ∧ c68Desc e t.vertex) ∧ (∃ t, InL t R ∧ c68Desc e t.vertex) := by
  simp only [c68Mixed,Bool.and_eq_true,List.any_eq_true,c68_descB_iff,c68_inL_mem]

def c68Stations (L : List (C68Mass b)) : List W :=
  [] :: bindL (fun t => sufs t.vertex) L

theorem c68_station_mem {L : List (C68Mass b)} {e : W} {t : C68Mass b}
    (ht : InL t L) (he : c68Desc e t.vertex) : InL e (c68Stations L) := by
  by_cases hz : e = []
  · exact Or.inl hz
  · exact Or.inr ((inL_bindL_iff _ _ _).mpr ⟨t,ht,(mem_sufs e t.vertex).mpr ⟨hz,he⟩⟩)

theorem c68_root_mixed (L R : List (C68Mass b)) (hL : L ≠ []) (hR : R ≠ []) :
    c68Mixed L R [] = true := by
  apply (c68_mixed_iff _ _ _).mpr
  constructor
  · cases L with
    | nil => exact (hL rfl).elim
    | cons t ts => exact ⟨t,Or.inl rfl,t.vertex,(appL_nil _).symm⟩
  · cases R with
    | nil => exact (hR rfl).elim
    | cons t ts => exact ⟨t,Or.inl rfl,t.vertex,(appL_nil _).symm⟩

theorem c68_separating_cut_deeper {s e x y : W}
    (hs : c68Desc s x) (ht : c68Desc s y) (hx : c68Desc e x) (hy : ¬ c68Desc e y) :
    PathLT (LocalStar.countL s) (LocalStar.countL e) := by
  rcases c68_desc_laminar hs hx with hl | hr
  · rcases TreeN.eq_or_lt_of_le (c68_desc_len hl) with he | h
    · have hse := c68_desc_len_eq hl he
      exact (hy (hse ▸ ht)).elim
    · exact h
  · exact (hy (c68_desc_trans hr ht)).elim

end LocalStar.SComplex
