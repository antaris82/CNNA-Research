import Rootless_F0_A0.PrimitiveOmegaCore
import LocalStar.FTree
import LocalStar.FreeTrace
import LocalStar.TwoStarFreeResp

namespace LocalStar
namespace Rootless

variable {b : TreeN}

/-- A region is an *existing* finite rooted FTree, positioned inside the
    rootless carrier. No local four-leaf operator is assigned to its vertices. -/
structure Region (b : TreeN) (axis : Child b) where
  base : Node b axis
  tree : FTree b

def regionVertex (axis : Child b) (R : Region b axis)
    (w : Word (Child b)) : Node b axis :=
  descend axis R.base w

theorem regionVertex_injective (axis : Child b) (R : Region b axis)
    {u v : Word (Child b)}
    (h : regionVertex axis R u = regionVertex axis R v) : u = v :=
  descend_injective axis R.base u v h

theorem region_edge_primitive (axis : Child b) (R : Region b axis)
    (e : Word.Edge (Child b)) :
    step axis (regionVertex axis R e.parent) e.sym =
      regionVertex axis R e.child := by
  rw [e.incid]
  rfl

/-- The image of a finite region's *existing* primitive edges; the edge list
    itself comes unchanged from `FTree.edges`. -/
def regionEdges (axis : Child b) (R : Region b axis) :
    List (Node b axis × Child b) :=
  R.tree.edges.map (fun e => (regionVertex axis R e.parent, e.sym))

theorem inclNodeSucc_regionVertex (axis : Child b) (R : Region b axis)
    (w : Word (Child b)) :
    inclNodeSucc axis (regionVertex axis R w) =
      descend (Child.inclSucc axis) (inclNodeSucc axis R.base)
        (ArityEmbedding.wordSucc w) :=
  inclNodeSucc_descend axis R.base w

theorem region_coordinates_same_base (axis : Child b)
    (R S : Region b axis) (hb : R.base = S.base)
    (u v : Word (Child b)) :
    regionVertex axis R u = regionVertex axis S v ↔ u = v := by
  constructor
  · intro h
    change descend axis R.base u = descend axis S.base v at h
    rw [← hb] at h
    exact descend_injective axis R.base u v h
  · intro h
    cases h
    change descend axis R.base u = descend axis S.base u
    rw [hb]

def omegaAddressHull (ws : List (Word (Child b))) : FTree b :=
  FTree.hullOf ([] :: ws) ⟨[], Or.inl rfl⟩

theorem omegaAddressHull_root (ws : List (Word (Child b))) :
    ListOps.InL [] (omegaAddressHull ws).verts :=
  (omegaAddressHull ws).anchor_mem

theorem omegaAddressHull_contains (ws : List (Word (Child b)))
    {w : Word (Child b)} (hw : ListOps.InL w ws) :
    ListOps.InL w (omegaAddressHull ws).verts :=
  FTree.hullOf_contains ([] :: ws) ⟨[], Or.inl rfl⟩ (Or.inr hw)

theorem omegaAddressHull_minimal (ws : List (Word (Child b)))
    (T : FTree b)
    (hr : ListOps.InL [] T.verts)
    (hw : ∀ w, ListOps.InL w ws → ListOps.InL w T.verts) :
    ∀ w, ListOps.InL w (omegaAddressHull ws).verts →
      ListOps.InL w T.verts := by
  apply FTree.hullOf_minimal ([] :: ws) ⟨[], Or.inl rfl⟩ hr
  intro w h
  cases h with
  | inl e =>
      cases e
      exact hr
  | inr h => exact hw w h

theorem omegaAddressHull_edge (ws : List (Word (Child b)))
    (w : Word (Child b)) (c : Child b)
    (hp : ListOps.InL w ws)
    (hc : ListOps.InL (c :: w) ws) :
    ListOps.InL (Word.edgeTo w c) (omegaAddressHull ws).edges := by
  apply (FTree.mem_edges_iff (omegaAddressHull ws) (Word.edgeTo w c)).mpr
  exact ⟨omegaAddressHull_contains ws hp,
    omegaAddressHull_contains ws hc⟩


theorem omegaAddressHull_coordinate_injective (axis : Child b)
    (z : TreeZ) {u v : Word (Child b)}
    (h : omegaNode axis (descend axis (Node.spine z) u) =
      omegaNode axis (descend axis (Node.spine z) v)) : u = v := by
  have he := omegaNode_injective axis h
  exact descend_injective axis (Node.spine z) u v he

theorem omegaAddressHull_vertex_realization (axis : Child b)
    (z : TreeZ) (ws : List (Word (Child b)))
    (vs : List (OmegaNode axis.idx))
    (hv : ∀ v, ListOps.InL v vs →
      ∃ w, ListOps.InL w ws ∧
        omegaDescend axis.idx (OmegaNode.spine z)
          (ArityEmbedding.wordOmega w) = v) :
    ∀ v, ListOps.InL v vs →
      ∃ w, ListOps.InL w (omegaAddressHull ws).verts ∧
        omegaNode axis (descend axis (Node.spine z) w) = v := by
  intro v h
  obtain ⟨w, hw, he⟩ := hv v h
  refine ⟨w, omegaAddressHull_contains ws hw, ?_⟩
  exact (omegaNode_descend axis (Node.spine z) w).trans he

theorem omegaAddressHull_edge_realization (axis : Child b)
    (z : TreeZ) (ws : List (Word (Child b)))
    (es : List (OmegaNode axis.idx × Child b))
    (he : ∀ e, ListOps.InL e es →
      ∃ w, ListOps.InL w ws ∧
        ListOps.InL (e.2 :: w) ws ∧
        omegaDescend axis.idx (OmegaNode.spine z)
          (ArityEmbedding.wordOmega w) = e.1) :
    ∀ e, ListOps.InL e es →
      ∃ w,
        ListOps.InL (Word.edgeTo w e.2) (omegaAddressHull ws).edges ∧
        omegaNode axis (descend axis (Node.spine z) w) = e.1 ∧
        omegaNode axis (descend axis (Node.spine z) (e.2 :: w)) =
          omegaStep axis.idx e.1 e.2.idx := by
  intro e h
  obtain ⟨w, hp, hc, hroot⟩ := he e h
  have hparent : omegaNode axis (descend axis (Node.spine z) w) = e.1 :=
    (omegaNode_descend axis (Node.spine z) w).trans hroot
  refine ⟨w, omegaAddressHull_edge ws w e.2 hp hc, hparent, ?_⟩
  calc
    omegaNode axis (descend axis (Node.spine z) (e.2 :: w)) =
        omegaStep axis.idx
          (omegaNode axis (descend axis (Node.spine z) w)) e.2.idx :=
      omegaNode_step axis (descend axis (Node.spine z) w) e.2
    _ = omegaStep axis.idx e.1 e.2.idx := by rw [hparent]

theorem omegaNode_reflect_descend (axis : Child b)
    (root : Node b axis) :
    ∀ (w : Word TreeN) (v : Node b axis),
      omegaDescend axis.idx (omegaNode axis root) w = omegaNode axis v →
      ∃ t : Word (Child b),
        ArityEmbedding.wordOmega t = w ∧ descend axis root t = v := by
  intro w
  induction w with
  | nil =>
      intro v h
      refine ⟨[], rfl, ?_⟩
      change omegaNode axis root = omegaNode axis v at h
      exact omegaNode_injective axis h
  | cons c w ih =>
      intro v h
      have hp :
          omegaDescend axis.idx (omegaNode axis root) w =
            omegaNode axis (parent axis v) := by
        have he := congrArg (omegaParent axis.idx) h
        change
          omegaParent axis.idx
            (omegaStep axis.idx
              (omegaDescend axis.idx (omegaNode axis root) w) c) =
          omegaParent axis.idx (omegaNode axis v) at he
        rw [omegaParent_step, ← omegaNode_parent] at he
        exact he
      have hc : c = (incoming axis v).idx := by
        have he := congrArg (omegaIncoming axis.idx) h
        change
          omegaIncoming axis.idx
            (omegaStep axis.idx
              (omegaDescend axis.idx (omegaNode axis root) w) c) =
          omegaIncoming axis.idx (omegaNode axis v) at he
        rw [omegaIncoming_step, ← omegaNode_incoming] at he
        exact he
      obtain ⟨t, ht, hv⟩ := ih (parent axis v) hp
      refine ⟨incoming axis v :: t, ?_, ?_⟩
      · change (incoming axis v).idx :: ArityEmbedding.wordOmega t = c :: w
        rw [← hc, ht]
      · change step axis (descend axis root t) (incoming axis v) = v
        rw [hv, step_parent]

theorem omega_anchored_address (axis : Child b) (z : TreeZ)
    (v : OmegaNode axis.idx)
    (hv : ∃ u : Node b axis, omegaNode axis u = v)
    (hc : OmegaInCone axis.idx (OmegaNode.spine z) v) :
    ∃ w : Word (Child b),
      omegaNode axis (descend axis (Node.spine z) w) = v := by
  obtain ⟨u, hu⟩ := hv
  obtain ⟨t, ht⟩ := hc
  have he :
      omegaDescend axis.idx (omegaNode axis (Node.spine z)) t =
        omegaNode axis u := by
    change omegaDescend axis.idx (OmegaNode.spine z) t = omegaNode axis u
    rw [ht, hu]
  obtain ⟨w, _, hw⟩ := omegaNode_reflect_descend axis (Node.spine z) t u he
  exact ⟨w, by rw [hw, hu]⟩

theorem omega_collect_vertex_addresses (axis : Child b) (z : TreeZ) :
    ∀ (vs : List (OmegaNode axis.idx)),
      (∀ v, ListOps.InL v vs →
        ∃ w : Word (Child b),
          omegaNode axis (descend axis (Node.spine z) w) = v) →
      ∃ ws : List (Word (Child b)),
        ∀ v, ListOps.InL v vs →
          ∃ w, ListOps.InL w ws ∧
            omegaNode axis (descend axis (Node.spine z) w) = v := by
  intro vs
  induction vs with
  | nil =>
      intro hv
      refine ⟨[], ?_⟩
      intro v h
      exact h.elim
  | cons v vs ih =>
      intro hv
      obtain ⟨w, hw⟩ := hv v (Or.inl rfl)
      obtain ⟨ws, hws⟩ := ih (by
        intro x hx
        exact hv x (Or.inr hx))
      refine ⟨w :: ws, ?_⟩
      intro x hx
      cases hx with
      | inl h =>
          cases h
          exact ⟨w, Or.inl rfl, hw⟩
      | inr h =>
          obtain ⟨t, ht, he⟩ := hws x h
          exact ⟨t, Or.inr ht, he⟩

theorem omega_collect_edge_addresses (axis : Child b) (z : TreeZ) :
    ∀ (es : List (OmegaNode axis.idx × TreeN)),
      (∀ e, ListOps.InL e es →
        ∃ w : Word (Child b), ∃ d : Child b,
          d.idx = e.2 ∧
          omegaNode axis (descend axis (Node.spine z) w) = e.1) →
      ∃ ws : List (Word (Child b)),
        ∀ e, ListOps.InL e es →
          ∃ w : Word (Child b), ∃ d : Child b,
            d.idx = e.2 ∧
            ListOps.InL w ws ∧ ListOps.InL (d :: w) ws ∧
            omegaNode axis (descend axis (Node.spine z) w) = e.1 := by
  intro es
  induction es with
  | nil =>
      intro he
      refine ⟨[], ?_⟩
      intro e h
      exact h.elim
  | cons e es ih =>
      intro he
      obtain ⟨w, d, hd, hw⟩ := he e (Or.inl rfl)
      obtain ⟨ws, hws⟩ := ih (by
        intro x hx
        exact he x (Or.inr hx))
      refine ⟨w :: (d :: w) :: ws, ?_⟩
      intro x hx
      cases hx with
      | inl h =>
          cases h
          exact ⟨w, d, hd, Or.inl rfl, Or.inr (Or.inl rfl), hw⟩
      | inr h =>
          obtain ⟨t, f, hf, hpt, hct, ht⟩ := hws x h
          exact ⟨t, f, hf, Or.inr (Or.inr hpt), Or.inr (Or.inr hct), ht⟩

theorem omega_finite_subgraph_hull
    (vs : List (OmegaNode TreeN.zero))
    (es : List (OmegaNode TreeN.zero × TreeN)) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ z : TreeZ, ∃ ws : List (Word (Child b)),
        (∀ v : OmegaNode TreeN.zero, ListOps.InL v vs →
          ∃ w : Word (Child b),
            ListOps.InL w (omegaAddressHull ws).verts ∧
            omegaNode (zeroAxis hb)
              (descend (zeroAxis hb) (Node.spine z) w) = v) ∧
        (∀ e : OmegaNode TreeN.zero × TreeN, ListOps.InL e es →
          ∃ w : Word (Child b), ∃ d : Child b,
            d.idx = e.2 ∧
            ListOps.InL (Word.edgeTo w d) (omegaAddressHull ws).edges ∧
            omegaNode (zeroAxis hb)
              (descend (zeroAxis hb) (Node.spine z) w) = e.1 ∧
            omegaNode (zeroAxis hb)
              (descend (zeroAxis hb) (Node.spine z) (d :: w)) =
                omegaStep TreeN.zero e.1 e.2) := by
  obtain ⟨b, hb, z, hv, he⟩ := omega_finite_anchored_stage vs es
  let axis : Child b := zeroAxis hb
  have hvs : ∀ v : OmegaNode TreeN.zero, ListOps.InL v vs →
      ∃ w : Word (Child b),
        omegaNode axis (descend axis (Node.spine z) w) = v := by
    intro v h
    obtain ⟨u, hu, hc⟩ := hv v h
    exact omega_anchored_address axis z v ⟨u, hu⟩ hc
  have hes : ∀ e : OmegaNode TreeN.zero × TreeN, ListOps.InL e es →
      ∃ w : Word (Child b), ∃ d : Child b,
        d.idx = e.2 ∧
        omegaNode axis (descend axis (Node.spine z) w) = e.1 := by
    intro e h
    obtain ⟨u, d, hu, hd, _, hc, _⟩ := he e h
    obtain ⟨w, hw⟩ := omega_anchored_address axis z e.1 ⟨u, hu⟩ hc
    exact ⟨w, d, hd, hw⟩
  obtain ⟨wsV, hwsV⟩ := omega_collect_vertex_addresses axis z vs hvs
  obtain ⟨wsE, hwsE⟩ := omega_collect_edge_addresses axis z es hes
  refine ⟨b, hb, z, ListOps.appL wsV wsE, ?_, ?_⟩
  · intro v hv'
    obtain ⟨w, hw, heq⟩ := hwsV v hv'
    refine ⟨w, ?_, heq⟩
    exact omegaAddressHull_contains (ListOps.appL wsV wsE)
      (ListOps.inL_appL_left wsE hw)
  · intro e he'
    obtain ⟨w, d, hd, hp, hc, heq⟩ := hwsE e he'
    have hparent : ListOps.InL w (ListOps.appL wsV wsE) :=
      ListOps.inL_appL_right wsV hp
    have hchild : ListOps.InL (d :: w) (ListOps.appL wsV wsE) :=
      ListOps.inL_appL_right wsV hc
    refine ⟨w, d, hd, omegaAddressHull_edge (ListOps.appL wsV wsE) w d
        hparent hchild, heq, ?_⟩
    have hs : omegaNode axis (descend axis (Node.spine z) (d :: w)) =
        omegaStep axis.idx
          (omegaNode axis (descend axis (Node.spine z) w)) d.idx :=
      omegaNode_step axis (descend axis (Node.spine z) w) d
    have hv : omegaStep axis.idx
        (omegaNode axis (descend axis (Node.spine z) w)) d.idx =
        omegaStep axis.idx e.1 d.idx :=
      congrArg (fun t : OmegaNode axis.idx => omegaStep axis.idx t d.idx) heq
    have hd' : omegaStep axis.idx e.1 d.idx =
        omegaStep axis.idx e.1 e.2 :=
      congrArg (omegaStep axis.idx e.1) hd
    exact hs.trans (hv.trans hd')


theorem omegaAddressHull_schur_freeResp
    {b : TreeN} (ws : List (Word (Child b)))
    (B : LocalStar.Ground.Terminals b)
    (hB : ∀ t, ListOps.InL t B.list →
      ListOps.InL t (omegaAddressHull ws).verts)
    (l : List (Word (Child b)))
    (hl : (omegaAddressHull ws).ValidSchedule B.memB l)
    (x y : Word (Child b)) :
    FTree.schurSeq (omegaAddressHull ws).lapT l x y =
      FTree.freeResp B x y := by
  have hnonempty : (omegaAddressHull ws).BNonempty B.memB := by
    obtain ⟨t, ht⟩ := B.nonempty
    exact ⟨t, hB t ht, LocalStar.memB_true ht⟩
  calc
    FTree.schurSeq (omegaAddressHull ws).lapT l x y =
        (omegaAddressHull ws).dtnMat B.memB x y :=
      FTree.schur_eq_dtn (omegaAddressHull ws) hnonempty hl x y
    _ = FTree.freeResp B x y :=
      FTree.dtnMat_eq_freeResp B hB x y

theorem omega_finite_subgraph_schur_freeResp
    (vs : List (OmegaNode TreeN.zero))
    (es : List (OmegaNode TreeN.zero × TreeN)) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ z : TreeZ, ∃ ws : List (Word (Child b)),
        (∀ v : OmegaNode TreeN.zero, ListOps.InL v vs →
          ∃ w : Word (Child b),
            ListOps.InL w (omegaAddressHull ws).verts ∧
            omegaNode (zeroAxis hb)
              (descend (zeroAxis hb) (Node.spine z) w) = v) ∧
        (∀ e : OmegaNode TreeN.zero × TreeN, ListOps.InL e es →
          ∃ w : Word (Child b), ∃ d : Child b,
            d.idx = e.2 ∧
            ListOps.InL (Word.edgeTo w d) (omegaAddressHull ws).edges ∧
            omegaNode (zeroAxis hb)
              (descend (zeroAxis hb) (Node.spine z) w) = e.1 ∧
            omegaNode (zeroAxis hb)
              (descend (zeroAxis hb) (Node.spine z) (d :: w)) =
                omegaStep TreeN.zero e.1 e.2) ∧
        (∀ (B : LocalStar.Ground.Terminals b),
          (∀ t, ListOps.InL t B.list →
            ListOps.InL t (omegaAddressHull ws).verts) →
          ∀ (l : List (Word (Child b))),
            (omegaAddressHull ws).ValidSchedule B.memB l →
            ∀ x y : Word (Child b),
              FTree.schurSeq (omegaAddressHull ws).lapT l x y =
                FTree.freeResp B x y) := by
  obtain ⟨b, hb, z, ws, hv, he⟩ := omega_finite_subgraph_hull vs es
  refine ⟨b, hb, z, ws, hv, he, ?_⟩
  intro B hB l hl x y
  exact omegaAddressHull_schur_freeResp ws B hB l hl x y


open CSR CRing TField TOField

theorem omegaAddressHull_twoStar_trace_offdiag
    {b : TreeN} (ws : List (Word (Child b)))
    (v : Word (Child b)) (c : Child b)
    (hB : ∀ t, ListOps.InL t (nbrTerminals v c).list →
      ListOps.InL t (omegaAddressHull ws).verts)
    {x y : UV b} (hx : IsNbr x) (hy : IsNbr y) (hxy : x ≠ y) :
    (omegaAddressHull ws).dtnMat (nbrTerminals v c).memB
      (uembed v c x) (uembed v c y) =
        -inv (natCast (K := QStar) (TreeN.succ b)) := by
  calc
    (omegaAddressHull ws).dtnMat (nbrTerminals v c).memB
        (uembed v c x) (uembed v c y) =
      FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) :=
        FTree.dtnMat_eq_freeResp (nbrTerminals v c) hB
          (uembed v c x) (uembed v c y)
    _ = -inv (natCast (K := QStar) (TreeN.succ b)) :=
      freeResp_nbr_offdiag v c hx hy hxy

theorem omegaAddressHull_twoStar_schur_offdiag
    {b : TreeN} (ws : List (Word (Child b)))
    (v : Word (Child b)) (c : Child b)
    (hB : ∀ t, ListOps.InL t (nbrTerminals v c).list →
      ListOps.InL t (omegaAddressHull ws).verts)
    (l : List (Word (Child b)))
    (hl : (omegaAddressHull ws).ValidSchedule (nbrTerminals v c).memB l)
    {x y : UV b} (hx : IsNbr x) (hy : IsNbr y) (hxy : x ≠ y) :
    FTree.schurSeq (omegaAddressHull ws).lapT l
      (uembed v c x) (uembed v c y) =
        -inv (natCast (K := QStar) (TreeN.succ b)) := by
  calc
    FTree.schurSeq (omegaAddressHull ws).lapT l
        (uembed v c x) (uembed v c y) =
      FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) :=
        omegaAddressHull_schur_freeResp ws (nbrTerminals v c) hB l hl
          (uembed v c x) (uembed v c y)
    _ = -inv (natCast (K := QStar) (TreeN.succ b)) :=
      freeResp_nbr_offdiag v c hx hy hxy

def twoStarOuterB {b : TreeN} (v : Word (Child b)) (c : Child b) :
    Word (Child b) → Bool :=
  fun x => FTree.dropB (c :: v) x && FTree.dropB v x

theorem twoStarOuterB_self {b : TreeN} (v : Word (Child b)) (c : Child b) :
    twoStarOuterB v c v = false := by
  unfold twoStarOuterB
  rw [FTree.dropB_self]
  cases FTree.dropB (c :: v) v <;> rfl

theorem twoStarOuterB_agree {b : TreeN} (v : Word (Child b)) (c : Child b)
    (x : Word (Child b)) (hx : x ≠ v) :
    FTree.dropB (c :: v) x = twoStarOuterB v c x := by
  unfold twoStarOuterB
  rw [FTree.dropB_ne hx]
  cases FTree.dropB (c :: v) x <;> rfl

theorem twoStarOuterB_nonempty {b : TreeN} (v : Word (Child b)) (c : Child b) :
    FTree.BNonempty (FTree.twoStarTree v c) (twoStarOuterB v c) := by
  refine ⟨c :: c :: v, FTree.twoStar_uembed_mem v c (UV.right c), ?_⟩
  change (FTree.dropB (c :: v) (c :: c :: v) && FTree.dropB v (c :: c :: v)) = true
  rw [FTree.dropB_ne (word_ne_child (c :: v) c).symm,
      FTree.dropB_ne (word_ne_grandchild v c c).symm]
  rfl

theorem twoStarOuterB_schur_second {b : TreeN}
    (v : Word (Child b)) (c : Child b) (x y : Word (Child b)) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c) x y =
      FTree.schurStep
        (FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))) v x y := by
  exact FTree.dtn_schur_step (FTree.twoStarTree v c)
    (S := FTree.dropB (c :: v)) (S' := twoStarOuterB v c) (v := v)
    (Or.inl rfl) (FTree.dropB_ne (word_ne_child v c))
    (twoStarOuterB_self v c)
    (fun x _ hx => twoStarOuterB_agree v c x hx)
    (twoStarOuterB_nonempty v c) x y

theorem twoStarOuterB_second_pivot_pos {b : TreeN}
    (v : Word (Child b)) (c : Child b) :
    𝟘 < K2 c UV.left UV.left := by
  have hp : 𝟘 < FTree.dtnMat (FTree.twoStarTree v c)
      (FTree.dropB (c :: v)) v v :=
    FTree.dtn_pivot_pos (FTree.twoStarTree v c)
      (S := FTree.dropB (c :: v)) (S' := twoStarOuterB v c) (v := v)
      (Or.inl rfl) (FTree.dropB_ne (word_ne_child v c))
      (twoStarOuterB_self v c)
      (fun x _ hx => twoStarOuterB_agree v c x hx)
      (twoStarOuterB_nonempty v c)
  change 𝟘 < FTree.dtnMat (FTree.twoStarTree v c)
      (FTree.dropB (c :: v)) (uembed v c UV.left) (uembed v c UV.left) at hp
  rw [FTree.twoStar_shared_elim] at hp
  exact hp

theorem twoStarOuterB_cross {b : TreeN}
    (v : Word (Child b)) (c d e : Child b) (hd : d ≠ c) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c)
      (d :: v) (e :: c :: v) =
        -(inv (K2 c UV.left UV.left) * inv (pivot c)) := by
  rw [twoStarOuterB_schur_second]
  unfold FTree.schurStep
  change
    FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
      (uembed v c (UV.mid d)) (uembed v c (UV.right e)) +
    -(FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c (UV.mid d)) (uembed v c UV.left) *
      FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c UV.left) (uembed v c (UV.right e)) *
      inv (FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c UV.left) (uembed v c UV.left))) = _
  rw [FTree.twoStar_shared_elim v c (UV.mid d) (UV.right e),
      FTree.twoStar_shared_elim v c (UV.mid d) UV.left,
      FTree.twoStar_shared_elim v c UV.left (UV.right e),
      FTree.twoStar_shared_elim v c UV.left UV.left,
      K2_mid_right, K2_mid_left hd, K2_left_right]
  simp only [zero_add, neg_mul, one_mul, neg_neg]
  rw [mul_comm (inv (pivot c)) (inv (K2 c UV.left UV.left))]

theorem twoStarOuterB_first_group {b : TreeN}
    (v : Word (Child b)) (c d e : Child b) (hd : d ≠ c) (he : e ≠ c) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c)
      (d :: v) (e :: v) =
        FinSum.delta e 𝟙 d + -inv (K2 c UV.left UV.left) := by
  rw [twoStarOuterB_schur_second]
  unfold FTree.schurStep
  change
    FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
      (uembed v c (UV.mid d)) (uembed v c (UV.mid e)) +
    -(FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c (UV.mid d)) (uembed v c UV.left) *
      FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c UV.left) (uembed v c (UV.mid e)) *
      inv (FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c UV.left) (uembed v c UV.left))) = _
  rw [FTree.twoStar_shared_elim v c (UV.mid d) (UV.mid e),
      FTree.twoStar_shared_elim v c (UV.mid d) UV.left,
      FTree.twoStar_shared_elim v c UV.left (UV.mid e),
      FTree.twoStar_shared_elim v c UV.left UV.left,
      K2_mid_mid hd, K2_mid_left hd, K2_left_mid he]
  simp only [neg_mul, one_mul, neg_neg, one_mul]

theorem twoStarOuterB_second_group {b : TreeN}
    (v : Word (Child b)) (c d e : Child b) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c)
      (d :: c :: v) (e :: c :: v) =
        (FinSum.delta e 𝟙 d + -inv (pivot c)) +
          -(inv (pivot c) * inv (pivot c) * inv (K2 c UV.left UV.left)) := by
  rw [twoStarOuterB_schur_second]
  unfold FTree.schurStep
  change
    FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
      (uembed v c (UV.right d)) (uembed v c (UV.right e)) +
    -(FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c (UV.right d)) (uembed v c UV.left) *
      FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c UV.left) (uembed v c (UV.right e)) *
      inv (FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v))
        (uembed v c UV.left) (uembed v c UV.left))) = _
  rw [FTree.twoStar_shared_elim v c (UV.right d) (UV.right e),
      FTree.twoStar_shared_elim v c (UV.right d) UV.left,
      FTree.twoStar_shared_elim v c UV.left (UV.right e),
      FTree.twoStar_shared_elim v c UV.left UV.left,
      K2_right_right, K2_right_left, K2_left_right]
  simp only [neg_mul, mul_neg, neg_neg]


def twoStarDenom {b : TreeN} (c : Child b) : QStar :=
  natCast (K := QStar) b * pivot c + -𝟙

theorem twoStarDenom_closed {b : TreeN} (c : Child b) :
    twoStarDenom c = natCast (K := QStar) (b * TreeN.succ b) + -𝟙 := by
  unfold twoStarDenom
  rw [pivot_eq, natCast_mul]

theorem twoStarDenom_factor {b : TreeN} (c : Child b) :
    K2 c UV.left UV.left * pivot c = twoStarDenom c := by
  rw [K2_left_left]
  unfold twoStarDenom
  rw [right_distrib, neg_mul, inv_mul_self (pivot_ne_zero c)]

theorem twoStarDenom_pos {b : TreeN} (v : Word (Child b)) (c : Child b) :
    𝟘 < twoStarDenom c := by
  rw [← twoStarDenom_factor c]
  apply mul_pos (twoStarOuterB_second_pivot_pos v c)
  rw [pivot_eq]
  exact natCast_pos (TreeN.zero_lt_succ b)

theorem twoStarDenom_ne_zero {b : TreeN} (v : Word (Child b)) (c : Child b) :
    twoStarDenom c ≠ 𝟘 :=
  ne_zero_of_pos (twoStarDenom_pos v c)

theorem twoStarInvSecond {b : TreeN} (v : Word (Child b)) (c : Child b) :
    inv (K2 c UV.left UV.left) = pivot c * inv (twoStarDenom c) := by
  have hk : K2 c UV.left UV.left ≠ 𝟘 :=
    ne_zero_of_pos (twoStarOuterB_second_pivot_pos v c)
  have hd : twoStarDenom c ≠ 𝟘 := twoStarDenom_ne_zero v c
  apply mul_left_cancel' hk
  rw [mul_inv_self hk, ← mul_assoc, twoStarDenom_factor c, mul_inv_self hd]

theorem twoStarDenom_balance {b : TreeN} (v : Word (Child b)) (c : Child b) :
    natCast (K := QStar) b * inv (twoStarDenom c) =
      inv (pivot c) + inv (pivot c) * inv (twoStarDenom c) := by
  have hp : pivot c ≠ 𝟘 := pivot_ne_zero c
  have hd : twoStarDenom c ≠ 𝟘 := twoStarDenom_ne_zero v c
  have hplus : twoStarDenom c + 𝟙 = natCast (K := QStar) b * pivot c := by
    unfold twoStarDenom
    rw [add_assoc, neg_add_cancel, add_zero]
  have hrep : natCast (K := QStar) b =
      inv (pivot c) * (twoStarDenom c + 𝟙) := by
    calc
      natCast (K := QStar) b = natCast b * 𝟙 := (mul_one _).symm
      _ = natCast b * (inv (pivot c) * pivot c) := by rw [inv_mul_self hp]
      _ = inv (pivot c) * (natCast b * pivot c) :=
        (mul_left_comm _ _ _).symm
      _ = inv (pivot c) * (twoStarDenom c + 𝟙) := by rw [hplus]
  calc
    natCast (K := QStar) b * inv (twoStarDenom c) =
        (inv (pivot c) * (twoStarDenom c + 𝟙)) * inv (twoStarDenom c) := by
          rw [hrep]
    _ = inv (pivot c) * ((twoStarDenom c + 𝟙) * inv (twoStarDenom c)) :=
          mul_assoc _ _ _
    _ = inv (pivot c) *
          (twoStarDenom c * inv (twoStarDenom c) + 𝟙 * inv (twoStarDenom c)) := by
          rw [right_distrib]
    _ = inv (pivot c) * (𝟙 + inv (twoStarDenom c)) := by
          rw [mul_inv_self hd, one_mul]
    _ = inv (pivot c) * 𝟙 + inv (pivot c) * inv (twoStarDenom c) :=
          left_distrib _ _ _
    _ = inv (pivot c) + inv (pivot c) * inv (twoStarDenom c) := by
          rw [mul_one]

theorem twoStarOuterB_cross_closed {b : TreeN}
    (v : Word (Child b)) (c d e : Child b) (hd : d ≠ c) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c)
      (d :: v) (e :: c :: v) = -inv (twoStarDenom c) := by
  rw [twoStarOuterB_cross v c d e hd, twoStarInvSecond v c]
  rw [mul_assoc, mul_comm (inv (twoStarDenom c)) (inv (pivot c)),
    ← mul_assoc, mul_inv_self (pivot_ne_zero c), one_mul]

theorem twoStarOuterB_first_group_closed {b : TreeN}
    (v : Word (Child b)) (c d e : Child b) (hd : d ≠ c) (he : e ≠ c) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c)
      (d :: v) (e :: v) =
        FinSum.delta e 𝟙 d + -(pivot c * inv (twoStarDenom c)) := by
  rw [twoStarOuterB_first_group v c d e hd he, twoStarInvSecond v c]

theorem twoStarOuterB_second_group_closed {b : TreeN}
    (v : Word (Child b)) (c d e : Child b) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c)
      (d :: c :: v) (e :: c :: v) =
        FinSum.delta e 𝟙 d +
          -(natCast (K := QStar) b * inv (twoStarDenom c)) := by
  rw [twoStarOuterB_second_group v c d e, twoStarInvSecond v c]
  have hprod : inv (pivot c) * inv (pivot c) *
      (pivot c * inv (twoStarDenom c)) =
      inv (pivot c) * inv (twoStarDenom c) := by
    calc
      inv (pivot c) * inv (pivot c) * (pivot c * inv (twoStarDenom c)) =
          inv (pivot c) * (inv (pivot c) * (pivot c * inv (twoStarDenom c))) :=
            mul_assoc _ _ _
      _ = inv (pivot c) * ((inv (pivot c) * pivot c) * inv (twoStarDenom c)) := by
            rw [← mul_assoc (inv (pivot c)) (pivot c) (inv (twoStarDenom c))]
      _ = inv (pivot c) * inv (twoStarDenom c) := by
            rw [inv_mul_self (pivot_ne_zero c), one_mul]
  rw [hprod, add_assoc, ← neg_add, ← twoStarDenom_balance v c]



theorem twoStarOuterB_symm {b : TreeN}
    (v : Word (Child b)) (c : Child b) (x y : Word (Child b)) :
    FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c) x y =
      FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c) y x :=
  FTree.dtnMat_symm (FTree.twoStarTree v c) (twoStarOuterB_nonempty v c) x y

theorem twoStarOuterB_row_sum {b : TreeN}
    (v : Word (Child b)) (c : Child b) (x : Word (Child b)) :
    LocalStar.sumL (FTree.twoStarTree v c).verts
      (fun y => FTree.dtnMat (FTree.twoStarTree v c) (twoStarOuterB v c) x y) = 𝟘 :=
  FTree.dtnMat_row_sum (FTree.twoStarTree v c) (twoStarOuterB_nonempty v c) x

theorem twoStarOuterB_psd {b : TreeN}
    (v : Word (Child b)) (c : Child b) (f : Word (Child b) → QStar) :
    𝟘 ≤ LocalStar.sumL (FTree.twoStarTree v c).verts
      (fun x => LocalStar.ind (twoStarOuterB v c x) *
        (f x * FTree.dtn (FTree.twoStarTree v c) (twoStarOuterB v c) f x)) :=
  FTree.dtn_psd (FTree.twoStarTree v c) (twoStarOuterB_nonempty v c) f

theorem twoStarDenom_pos_global {b : TreeN} (c : Child b) :
    𝟘 < twoStarDenom c :=
  twoStarDenom_pos ([] : Word (Child b)) c

theorem twoStarDenom_ne_zero_global {b : TreeN} (c : Child b) :
    twoStarDenom c ≠ 𝟘 :=
  ne_zero_of_pos (twoStarDenom_pos_global c)

end Rootless
end LocalStar
















