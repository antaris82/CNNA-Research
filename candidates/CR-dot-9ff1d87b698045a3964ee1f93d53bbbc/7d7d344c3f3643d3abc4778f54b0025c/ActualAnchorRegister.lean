import RegisterDirectSum

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.ActualAnchorRegister
open ActualRegisterProjection WordRegisterTail RegisterCutUpdate RegisterWordTransport RegisterPrefixMask
  RegisterDirectSum SectorProjectedBoundary

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r164EdgeCoord
local notation "z" => TreeN.zero
local notation "s" => TreeN.succ

def childIncl (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (c : Child (width a)) : Child (width d) :=
  omegaHaarStageChildIncl a.b d.b h.1 c

def childMask (a d : OmegaHaarAnchorIndex) (c : Child (width d)) : Option (Child (width a)) :=
  if hc : TreeN.PathLT c.idx (width a) then some ⟨c.idx,hc⟩ else none

theorem child_mask_incl (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (c : Child (width a)) :
    childMask a d (childIncl a d h c) = some c := by
  unfold childMask
  change (if hc : TreeN.PathLT c.idx (width a) then some ⟨c.idx,hc⟩ else none) = some c
  rw [dite_eq_left c.lt]

theorem child_mask_sound (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (c : Child (width d)) (j : Child (width a)) (hm : childMask a d c = some j) :
    c = childIncl a d h j := by
  unfold childMask at hm
  by_cases hc : TreeN.PathLT c.idx (width a)
  · rw [dite_eq_left hc] at hm
    cases hm
    exact Child.ext rfl
  · rw [dite_eq_right hc] at hm
    cases hm

theorem translate_mask_complete (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (t : SectorWord a) :
    RegisterWordTransport.translate (childMask a d) (mapL (childIncl a d h) t) = some t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    change (childMask a d (childIncl a d h c)).bind
      (fun j => (RegisterWordTransport.translate (childMask a d) (mapL (childIncl a d h) t)).map (fun v => j::v)) = _
    rw [child_mask_incl,ih]
    rfl

theorem translate_mask_sound (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (t : SectorWord a)
    (hh : RegisterWordTransport.translate (childMask a d) v = some t) : v = mapL (childIncl a d h) t := by
  induction v generalizing t with
  | nil =>
    change some [] = some t at hh
    cases hh
    rfl
  | cons c v ih =>
    change (childMask a d c).bind (fun j => (RegisterWordTransport.translate (childMask a d) v).map (fun u => j::u)) = _ at hh
    cases hc : childMask a d c with
    | none => rw [hc] at hh; cases hh
    | some j =>
      rw [hc] at hh
      cases ht : RegisterWordTransport.translate (childMask a d) v with
      | none => rw [ht] at hh; cases hh
      | some u =>
        rw [ht] at hh
        cases hh
        change c::v = childIncl a d h j::mapL (childIncl a d h) u
        rw [child_mask_sound a d h c j hc,ih u ht]

theorem anchor_node_image (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (hv : node d v = a.root) (w : SectorWord a) :
    node d (appL (mapL (childIncl a d h) w) v) = node a w := by
  unfold node at *
  rw [omegaSelectedWordNode_appL, hv]
  exact omegaSelectedWordNode_embedding z a.root (width a) (width d) (childIncl a d h) (fun _ => rfl) w

theorem anchor_edge_image (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (hv : node d v = a.root) (w : SectorWord a) (c : Child (width a)) :
    (node d (appL (mapL (childIncl a d h) w) v),(childIncl a d h c).idx) = (node a w,c.idx) := by
  rw [anchor_node_image a d h v hv w]
  rfl

def Binds (p : N) (d : OmegaHaarAnchorIndex) (x : H p) (e : NamedProfile (Child (width d))) : Prop :=
  ∀ w c, C p x (node d w,c.idx) = ofQ (e.read (c::w))

def subchartProfile (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (v : SectorWord d)
    (e : NamedProfile (Child (width d))) : NamedProfile (Child (width a)) :=
  ⟨e.Id,restrict e.bank (childIncl a d h) v,e.out⟩

theorem subchart_binds (p : N) (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (hv : node d v = a.root) (x : H p) (e : NamedProfile (Child (width d)))
    (he : Binds p d x e) : Binds p a x (subchartProfile a d h v e) := by
  intro w c
  let u := appL (mapL (childIncl a d h) w) v
  have hh := he u (childIncl a d h c)
  change C p x (node d u,(childIncl a d h c).idx) = _ at hh
  rw [anchor_edge_image a d h v hv w c] at hh
  change C p x (node a w,c.idx) = ofQ ((restrict e.bank (childIncl a d h) v).read e.out (c::w))
  rw [restrict_eval]
  exact hh

def placedProjection (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (v : SectorWord d)
    (e : NamedProfile (Child (width d))) : NamedProfile (Child (width d)) :=
  let f := subchartProfile a d h v e
  prependPath v ⟨_,select (cutExtension f.bank f.out) (childMask a d) [],
    Sum.elim (fun _ => 𝟙) (fun _ => 𝟘)⟩

theorem placed_projection_formula (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (e : NamedProfile (Child (width d))) (t : SectorWord d) :
    (placedProjection a d h v e).read t =
      match (stripSuffix v t).bind (RegisterWordTransport.translate (childMask a d)) with
      | none => 𝟘
      | some u => rationalIncoming a (Description.meanName (a := a) (subchartProfile a d h v e).bank (subchartProfile a d h v e).out) u := by
  unfold placedProjection
  rw [prependPath_eval]
  unfold prefixRead
  cases hs : stripSuffix v t with
  | none => rfl
  | some t' =>
    change (select _ (childMask a d) []).read _ t' = _
    rw [select_eval]
    unfold selectedRead
    cases ht : RegisterWordTransport.translate (childMask a d) t' with
    | none => simp only [Option.bind,ht]
    | some u =>
      change (cutExtension (subchartProfile a d h v e).bank (subchartProfile a d h v e).out).read
        (Sum.elim (fun _ => 𝟙) (fun _ => 𝟘)) (appL u []) = _
      rw [appL_nil,cutExtension,extendFront_eval,read_zero,one_mul,add_zero]
      simp only [Option.bind,ht]

theorem admitted_word_image (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (hv : node d v = a.root) (t : SectorWord d) (c : Child (width d)) (n : TreeN)
    (he : InL (node d t,c.idx) (omegaSectorEdgeCut z a.root (width a) n)) :
    ∃ (w : SectorWord a) (j : Child (width a)),
      (node d t,c.idx) = (node a w,j.idx) ∧
      (stripSuffix v (c::t)).bind (RegisterWordTransport.translate (childMask a d)) = some (j::w) := by
  obtain ⟨w,j,_,hw⟩ := omegaSectorEdgeCut_member z a.root (width a) n (node d t,c.idx) he
  change (node d t,c.idx) = (node a w,j.idx) at hw
  have hn := anchor_edge_image a d h v hv w j
  have hh := hw.trans hn.symm
  have ht := omegaSelectedWordNode_injective z d.root t (appL (mapL (childIncl a d h) w) v) (congrArg Prod.fst hh)
  have hc : c = childIncl a d h j := Child.ext (congrArg Prod.snd hh)
  refine ⟨w,j,hw,?_⟩
  rw [hc,ht]
  change (stripSuffix v (appL (mapL (childIncl a d h) (j::w)) v)).bind (RegisterWordTransport.translate (childMask a d)) =
    some (j::w)
  rw [stripSuffix_complete]
  exact translate_mask_complete a d h (j::w)

theorem word_image_edge (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (hv : node d v = a.root) (t : SectorWord d) (c : Child (width d))
    (w : SectorWord a) (j : Child (width a))
    (hw : (stripSuffix v (c::t)).bind (RegisterWordTransport.translate (childMask a d)) = some (j::w)) :
    (node d t,c.idx) = (node a w,j.idx) := by
  cases hs : stripSuffix v (c::t) with
  | none => rw [hs] at hw; cases hw
  | some u =>
    rw [hs] at hw
    have hu := translate_mask_sound a d h u (j::w) hw
    have ht := stripSuffix_sound v (c::t) u hs
    rw [hu] at ht
    change c::t = childIncl a d h j::appL (mapL (childIncl a d h) w) v at ht
    cases ht
    exact anchor_edge_image a d h v hv w j

theorem placed_projection_binds (p : N) (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (hv : node d v = a.root) (x : H p) (e : NamedProfile (Child (width d)))
    (he : Binds p d x e) :
    Binds p d (omegaHaarCompletion_reminimize p a x) (placedProjection a d h v e) := by
  intro w c
  rw [placed_projection_formula]
  have hsub := subchart_binds p a d h v hv x e he
  let recovered := (stripSuffix v (c::w)).bind (RegisterWordTransport.translate (childMask a d))
  let means := Description.meanName (a := a) (subchartProfile a d h v e).bank (subchartProfile a d h v e).out
  change C p (omegaHaarCompletion_reminimize p a x) (node d w,c.idx) =
    ofQ (match recovered with | none => 𝟘 | some u => rationalIncoming a means u)
  have omitted (hn : ∀ u : SectorWord a, ∀ j : Child (width a), recovered ≠ some (j::u)) :
      C p (omegaHaarCompletion_reminimize p a x) (node d w,c.idx) = 𝟘 := by
    rw [r164EdgeCoord_drop]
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
      change _ = ofQ (𝟘 : QStar)
      rw [ofQ_zero]
      exact omitted (fun _ _ hbad => by rw [ht] at hbad; cases hbad)
    | cons j u =>
      rw [word_image_edge a d h v hv w c u j ht]
      exact actual_rational_edge p a x _ (Description.mean_limit (a := a) (subchartProfile a d h v e).bank p x _ hsub) u j

def reflectedProfile (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (v : SectorWord d)
    (e : NamedProfile (Child (width d))) : NamedProfile (Child (width d)) :=
  linComb (placedProjection a d h v e) e (𝟙+𝟙) (-𝟙)

theorem reflected_profile_binds (p : N) (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : SectorWord d) (hv : node d v = a.root) (x : H p) (e : NamedProfile (Child (width d)))
    (he : Binds p d x e) :
    Binds p d (omegaHaarCompletion_reflection p a x) (reflectedProfile a d h v e) := by
  intro w c
  have hh := placed_projection_binds p a d h v hv x e he w c
  have hr := he w c
  unfold reflectedProfile
  rw [linComb_read,neg_mul,one_mul]
  unfold r164EdgeCoord at hh hr ⊢
  rw [omegaHaarCompletion_reflection,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,hh,hr,ofQ_add,ofQ_mul,ofQ_neg]
  rfl

end LocalStar.Rootless.ActualAnchorRegister
