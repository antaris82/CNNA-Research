import ActualAnchorRegister
import Phase3_0152.PrimitiveWordEval

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ActualRegisterWord
open ActualRegisterProjection WordRegisterTail RegisterCutUpdate RegisterWordTransport RegisterPrefixMask
  RegisterDirectSum SectorProjectedBoundary ActualAnchorRegister

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r164EdgeCoord
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => omegaHaarCompletion_reminimize

def HasProfile (p : N) (d : OmegaHaarAnchorIndex) (x : H p) : Prop :=
  ∃ e : NamedProfile (Child (width d)), Binds p d x e

theorem locate {a d : OmegaHaarAnchorIndex} (h : OmegaHaarAnchorLE a d) :
    ∃ v : SectorWord d, node d v = a.root :=
  (omegaSelectedWordReach_iff_image z d.root (width d) a.root).mp h.2

theorem has_profile_projection {p : N} {d a : OmegaHaarAnchorIndex} (h : OmegaHaarAnchorLE a d)
    {x : H p} (he : HasProfile p d x) : HasProfile p d (P p a x) := by
  obtain ⟨v,hv⟩ := locate h
  obtain ⟨e,he⟩ := he
  exact ⟨_,placed_projection_binds p a d h v hv x e he⟩

theorem has_profile_reflection {p : N} {d a : OmegaHaarAnchorIndex} (h : OmegaHaarAnchorLE a d)
    {x : H p} (he : HasProfile p d x) : HasProfile p d (omegaHaarCompletion_reflection p a x) := by
  obtain ⟨v,hv⟩ := locate h
  obtain ⟨e,he⟩ := he
  exact ⟨_,reflected_profile_binds p a d h v hv x e he⟩

theorem has_profile_difference {p : N} {d : OmegaHaarAnchorIndex} {x y : H p}
    (hx : HasProfile p d x) (hy : HasProfile p d y) :
    HasProfile p d (omegaHaarCompletion_difference p x y) := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hy
  refine ⟨linComb e f 𝟙 (-𝟙),?_⟩
  intro w c
  rw [linComb_read,one_mul,neg_mul,one_mul,ofQ_add,ofQ_neg,← he w c,← hf w c]
  exact omegaHaarCompletion_pair_difference_left p x y _

theorem has_profile_word {p : N} {d : OmegaHaarAnchorIndex} (cuts : List OmegaHaarAnchorIndex)
    (hc : ∀ a, InL a cuts → OmegaHaarAnchorLE a d) {x : H p} (hx : HasProfile p d x) :
    HasProfile p d (p3psWord p cuts x) := by
  induction cuts generalizing x with
  | nil => exact hx
  | cons a cuts ih =>
    change HasProfile p d (p3psWord p cuts (omegaHaarCompletion_reflection p a x))
    exact ih (fun q hq => hc q (Or.inr hq)) (has_profile_reflection (hc a (Or.inl rfl)) hx)

theorem common_anchor (a : OmegaHaarAnchorIndex) (cuts : List OmegaHaarAnchorIndex) :
    ∃ d, OmegaHaarAnchorLE a d ∧ ∀ t, InL t cuts → OmegaHaarAnchorLE t d := by
  induction cuts with
  | nil => exact ⟨a,omegaHaarAnchorLE_refl a,fun _ h => h.elim⟩
  | cons t cuts ih =>
    obtain ⟨d,ha,hd⟩ := ih
    obtain ⟨y,ht,hy⟩ := omegaHaarAnchorLE_common t d
    refine ⟨y,omegaHaarAnchorLE_trans a d y ha hy,?_⟩
    intro g hg
    cases hg with
    | inl he =>
      rw [he]
      exact ht
    | inr hs => exact omegaHaarAnchorLE_trans g d y (hd g hs) hy

theorem rational_on_covered_edge {p : N} {d a : OmegaHaarAnchorIndex} (h : OmegaHaarAnchorLE a d)
    {x : H p} (hx : HasProfile p d x) (w : SectorWord a) (c : Child (width a)) :
    ∃ q : QStar, C p x (node a w,c.idx) = ofQ q := by
  obtain ⟨v,hv⟩ := locate h
  obtain ⟨e,he⟩ := hx
  have hh := subchart_binds p a d h v hv x e he w c
  exact ⟨_,hh⟩

def placeSupported (a d : OmegaHaarAnchorIndex) (v : SectorWord d)
    (e : NamedProfile (Child (width a))) : NamedProfile (Child (width d)) :=
  prependPath v ⟨_,select e.bank (childMask a d) [],e.out⟩

theorem place_supported_formula (a d : OmegaHaarAnchorIndex) (v : SectorWord d)
    (e : NamedProfile (Child (width a))) (t : SectorWord d) :
    (placeSupported a d v e).read t =
      match (stripSuffix v t).bind (RegisterWordTransport.translate (childMask a d)) with
      | none => 𝟘
      | some u => e.read u := by
  unfold placeSupported
  rw [prependPath_eval]
  unfold prefixRead
  cases hs : stripSuffix v t with
  | none => rfl
  | some t' =>
    change (select e.bank (childMask a d) []).read e.out t' = _
    rw [select_eval]
    unfold selectedRead
    cases ht : RegisterWordTransport.translate (childMask a d) t' with
    | none => simp only [Option.bind,ht]
    | some u =>
      simp only [Option.bind,ht,appL_nil]
      rfl

theorem transfer_supported {p : N} {a d : OmegaHaarAnchorIndex} (h : OmegaHaarAnchorLE a d)
    {x : H p} (e : NamedProfile (Child (width a))) (he : Binds p a x e) (hroot : e.read [] = 𝟘)
    (hfix : P p a x = x) : HasProfile p d x := by
  obtain ⟨v,hv⟩ := locate h
  refine ⟨placeSupported a d v e,?_⟩
  intro w c
  rw [place_supported_formula]
  let recovered := (stripSuffix v (c::w)).bind (RegisterWordTransport.translate (childMask a d))
  change C p x (node d w,c.idx) =
    ofQ (match recovered with | none => 𝟘 | some u => e.read u)
  have omitted (hn : ∀ u : SectorWord a, ∀ j : Child (width a), recovered ≠ some (j::u)) :
      C p x (node d w,c.idx) = 𝟘 := by
    rw [← hfix,r164EdgeCoord_drop]
    apply omegaHaarCompletion_reminimize_omittedEdge_zero
    intro n ha
    obtain ⟨u,j,_,hh⟩ := admitted_word_image a d h v hv w c n ha
    exact hn u j hh
  cases ht : recovered with
  | none =>
    rw [ofQ_zero]
    exact omitted (fun _ _ hbad => by rw [ht] at hbad; cases hbad)
  | some u =>
    cases u with
    | nil =>
      change _ = ofQ (e.read [])
      rw [hroot,ofQ_zero]
      exact omitted (fun _ _ hbad => by rw [ht] at hbad; cases hbad)
    | cons j u =>
      rw [word_image_edge a d h v hv w c u j ht]
      exact he u j

end LocalStar.Rootless.ActualRegisterWord
