import Rootless_Global.G438FiniteHaarFamilies

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaDescend_appL_words (axis : TreeN) (root : OmegaNode axis) (s t : Word TreeN) :
    omegaDescend axis root (appL s t) = omegaDescend axis (omegaDescend axis root t) s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    change omegaStep axis (omegaDescend axis root (appL s t)) c =
      omegaStep axis (omegaDescend axis (omegaDescend axis root t) s) c
    rw [ih]

theorem omegaHaarAppL_split {α : Type} (s t u v : Word α) (h : appL s u = appL t v) :
    (∃ a, u = appL a v) ∨ (∃ a, v = appL a u) := by
  induction s generalizing t with
  | nil => exact Or.inl ⟨t,h⟩
  | cons c s ih =>
    cases t with
    | nil => exact Or.inr ⟨c::s,h.symm⟩
    | cons d t => exact ih t (List.cons.inj h).2

theorem omegaHaarSelected_suffix_reflect {q : TreeN} (s : Word TreeN) (u v : Word (Child q))
    (h : appL s (ArityEmbedding.wordOmega u) = ArityEmbedding.wordOmega v) :
    ∃ t : Word (Child q), v = appL t u := by
  induction s generalizing v with
  | nil => exact ⟨[],(ArityEmbedding.wordOmega_injective h).symm⟩
  | cons a s ih =>
    cases v with
    | nil => cases h
    | cons c v =>
      have h' : a :: appL s (ArityEmbedding.wordOmega u) = c.idx :: ArityEmbedding.wordOmega v := h
      obtain ⟨t,ht⟩ := ih v (List.cons.inj h').2
      exact ⟨c::t,congrArg (List.cons c) ht⟩

theorem omegaSelectedCone_iff_suffix (axis : TreeN) (root : OmegaNode axis) {q : TreeN} (u v : Word (Child q)) :
    OmegaInCone axis (omegaSelectedWordNode axis root u) (omegaSelectedWordNode axis root v) ↔
      ∃ t : Word (Child q), v = appL t u := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h
    apply omegaHaarSelected_suffix_reflect s u v
    apply omegaDescend_word_injective axis root
    rw [omegaDescend_appL_words]
    exact hs
  · intro h
    obtain ⟨t,ht⟩ := h
    rw [ht,omegaSelectedWordNode_appL]
    exact ⟨ArityEmbedding.wordOmega t,rfl⟩

theorem omegaSelectedCone_overlap_comparable (axis : TreeN) (root : OmegaNode axis) {q : TreeN}
    (u v : Word (Child q)) (x : OmegaNode axis)
    (hu : OmegaInCone axis (omegaSelectedWordNode axis root u) x)
    (hv : OmegaInCone axis (omegaSelectedWordNode axis root v) x) :
    (∃ t : Word (Child q), u = appL t v) ∨ (∃ t : Word (Child q), v = appL t u) := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  have h : appL s (ArityEmbedding.wordOmega u) = appL t (ArityEmbedding.wordOmega v) := by
    apply omegaDescend_word_injective axis root
    rw [omegaDescend_appL_words axis root s (ArityEmbedding.wordOmega u),
      omegaDescend_appL_words axis root t (ArityEmbedding.wordOmega v)]
    exact hs.trans ht.symm
  cases omegaHaarAppL_split s t _ _ h with
  | inl h =>
    obtain ⟨a,ha⟩ := h
    exact Or.inl (omegaHaarSelected_suffix_reflect a v u ha.symm)
  | inr h =>
    obtain ⟨a,ha⟩ := h
    exact Or.inr (omegaHaarSelected_suffix_reflect a u v ha.symm)

theorem omegaHaarWordsSeparated_of_ne (root : OmegaNode TreeN.zero) {q : TreeN}
    (u v : Word (Child q)) (hne : u ≠ v) : OmegaHaarWordsSeparated root u v := by
  let x := omegaSelectedWordNode TreeN.zero root u
  let y := omegaSelectedWordNode TreeN.zero root v
  letI : Decidable (OmegaInCone TreeN.zero x y) := omegaConeDecidable x y
  letI : Decidable (OmegaInCone TreeN.zero y x) := omegaConeDecidable y x
  by_cases hxy : OmegaInCone TreeN.zero x y
  · obtain ⟨w,hw⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root u v).mp hxy
    cases w with
    | nil => exact (hne hw.symm).elim
    | cons c t => exact Or.inr (Or.inl ⟨t,c,hw⟩)
  · by_cases hyx : OmegaInCone TreeN.zero y x
    · obtain ⟨w,hw⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root v u).mp hyx
      cases w with
      | nil => exact (hne hw).elim
      | cons c t => exact Or.inr (Or.inr ⟨t,c,hw⟩)
    · apply Or.inl
      intro a ha hb
      cases omegaSelectedCone_overlap_comparable TreeN.zero root u v a ha hb with
      | inl h => exact hyx ((omegaSelectedCone_iff_suffix TreeN.zero root v u).mpr h)
      | inr h => exact hxy ((omegaSelectedCone_iff_suffix TreeN.zero root u v).mpr h)

theorem omegaHaarWordsSeparated_ne (root : OmegaNode TreeN.zero) {q : TreeN}
    (u v : Word (Child q)) (h : OmegaHaarWordsSeparated root u v) : u ≠ v := by
  intro he
  subst v
  cases h with
  | inl h =>
    have hr : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root u) (omegaSelectedWordNode TreeN.zero root u) := ⟨[],rfl⟩
    exact h _ hr hr
  | inr h =>
    cases h with
    | inl h =>
      obtain ⟨t,d,hd⟩ := h
      cases WordAlg.appL_eq_self hd.symm
    | inr h =>
      obtain ⟨t,d,hd⟩ := h
      cases WordAlg.appL_eq_self hd.symm

theorem omegaHaarSeparatedFamily_iff_nodup {α : Type} {q : TreeN} (root : OmegaNode TreeN.zero)
    (w : α → Word (Child q)) (L : List α) : OmegaHaarSeparatedFamily root w L ↔ NodupL (mapL w L) := by
  induction L with
  | nil => exact ⟨fun _ => trivial,fun _ => trivial⟩
  | cons a L ih =>
    constructor
    · intro h
      refine ⟨?_,ih.mp h.2⟩
      intro hm
      obtain ⟨b,hb,he⟩ := inL_mapL_inv hm
      exact omegaHaarWordsSeparated_ne root (w a) (w b) (h.1 b hb) he
    · intro h
      refine ⟨?_,ih.mpr h.2⟩
      intro b hb
      apply omegaHaarWordsSeparated_of_ne root (w a) (w b)
      intro he
      apply h.1
      rw [he]
      exact inL_mapL w hb

theorem omegaHaarFamily_distinct_energy_exact {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ (TreeN.succ b)))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α)
    (hn : NodupL (mapL w L))
    (hbal : ∀ a, InL a L → FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A a c.idx) = 𝟘) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => sumL L (fun a => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (w a)) (A a) x))
      (sumL L (fun a => omegaBalancedAmplitudeNorm (TreeN.succ b) (A a) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))))) :=
  omegaHaarFamily_energy_exact b root w A z label hl L ((omegaHaarSeparatedFamily_iff_nodup root w L).mpr hn) hbal

end Rootless
end LocalStar
