import Phase3_0148.GenesisEdgePreparation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity

open ListOps CSR CRing TField TOField TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "ad" => omegaHaarCompletion_add
local notation "ip" => omegaHaarCompletion_pair
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "S" => omegaStep TreeN.zero

def p3netDelta (p : N) (a d : OmegaHaarAnchorIndex) (x : H p) : H p :=
  D p (P p a x) (P p d x)

theorem p3net_delta_symm (p : N) (a d : OmegaHaarAnchorIndex) (x y : H p) :
    ip p (p3netDelta p a d x) y = ip p x (p3netDelta p a d y) := by
  unfold p3netDelta
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

theorem p3net_delta_chain (p : N) (a d e : OmegaHaarAnchorIndex) (x : H p) :
    p3netDelta p a e x = ad p (p3netDelta p a d x) (p3netDelta p d e x) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  unfold p3netDelta
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    add_assoc,← add_assoc (-(ip p y (P p d x))),neg_add_cancel,zero_add]

theorem p3net_nested_disjoint (p : N) (a d e : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE d a) (he : OmegaHaarAnchorLE e d) (x : H p) :
    p3netDelta p a d (p3netDelta p d e x) = Z p := by
  unfold p3netDelta
  have hea := omegaHaarAnchorLE_trans e d a he hd
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_up _ _ _ hd,
    omegaHaarCompletion_reminimize_nested_up _ _ _ hea,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_nested_up _ _ _ he]
  exact (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl

theorem p3net_chain_pair_zero (p : N) (a d e : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE d a) (he : OmegaHaarAnchorLE e d) (x y : H p) :
    ip p (p3netDelta p a d x) (p3netDelta p d e y) = 𝟘 := by
  rw [p3net_delta_symm,p3net_nested_disjoint _ _ _ _ hd he,omegaHaarCompletion_pair_zero_right]

theorem p3net_nested_disjoint_reverse (p : N) (a d e : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE d a) (he : OmegaHaarAnchorLE e d) (x : H p) :
    p3netDelta p d e (p3netDelta p a d x) = Z p := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [← p3net_delta_symm,omegaHaarCompletion_pair_comm,
    p3net_chain_pair_zero _ _ _ _ hd he,omegaHaarCompletion_pair_zero_right]

theorem p3net_edge_through_node (p u : N) (b c d : TreeN)
    (hc : TreeN.PathLT c (r248Arity b)) (hd : TreeN.PathLT d (r248Arity b)) (x : H p) :
    p3netDelta p (A u b) (A (S (S u c) d) b) x =
      ad p (p3gpEdge p u b c x) (p3gpEdge p (S u c) b d x) ∧
    ip p (p3gpEdge p u b c x) (p3gpEdge p (S u c) b d x) = 𝟘 := by
  exact ⟨p3net_delta_chain _ _ (A (S u c) b) _ _,
    p3net_chain_pair_zero _ _ _ _ (p3gp_anchor_le u b c hc) (p3gp_anchor_le (S u c) b d hd) _ _⟩

theorem p3net_child_cross_zero (p u : N) (b c d : TreeN) (hne : c ≠ d) (x : H p) :
    P p (A (S u c) b) (P p (A (S u d) b) x) = Z p :=
  omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (p3gp_sibling_disjoint u b b c d hne)

theorem p3net_sibling_visible_in_complement (p u : N) (b c d : TreeN)
    (hc : TreeN.PathLT c (r248Arity b)) (hd : TreeN.PathLT d (r248Arity b)) (hne : c ≠ d) (x : H p) :
    p3gpEdge p u b c (P p (A (S u d) b) x) = P p (A (S u d) b) x := by
  exact (p3gp_fixed_iff p u b c hc _).mpr
    ⟨omegaHaarCompletion_reminimize_nested_up _ _ _ (p3gp_anchor_le u b d hd) _,
      p3net_child_cross_zero p u b c d hne x⟩

theorem p3net_sibling_product (p u : N) (b c d : TreeN)
    (hc : TreeN.PathLT c (r248Arity b)) (hd : TreeN.PathLT d (r248Arity b)) (hne : c ≠ d) (x : H p) :
    p3gpEdge p u b c (p3gpEdge p u b d x) =
      D p (P p (A u b) x) (ad p (P p (A (S u c) b) x) (P p (A (S u d) b) x)) := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_nested_up _ _ _ (p3gp_anchor_le u b d hd),
    omegaHaarCompletion_reminimize_nested_down _ _ _ (p3gp_anchor_le u b c hc),
    p3net_child_cross_zero _ _ _ _ _ hne,p3gp_difference_zero_right]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,neg_add,add_assoc,
    add_comm (-(ip p w (P p (A (S u d) b) x)))]

theorem p3net_sibling_complements_commute (p u : N) (b c d : TreeN)
    (hc : TreeN.PathLT c (r248Arity b)) (hd : TreeN.PathLT d (r248Arity b)) (hne : c ≠ d) (x : H p) :
    p3gpEdge p u b c (p3gpEdge p u b d x) = p3gpEdge p u b d (p3gpEdge p u b c x) := by
  rw [p3net_sibling_product p u b c d hc hd hne,
    p3net_sibling_product p u b d c hd hc (fun e => hne e.symm),omegaHaarCompletion_add_comm]

def p3netPathSum (p u : N) (b : TreeN) : R248Word b → H p → H p
  | [], _ => Z p
  | c::w, x => ad p (p3netPathSum p u b w x)
      (p3gpEdge p (omegaSelectedWordNode TreeN.zero u w) b c.idx x)

theorem p3net_path_telescope (p u : N) (b : TreeN) (w : R248Word b) (x : H p) :
    p3netPathSum p u b w x = p3netDelta p (A u b) (r249Deep u b b w) x := by
  induction w with
  | nil => exact ((omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl).symm
  | cons c w ih =>
    change ad p (p3netPathSum p u b w x)
      (p3netDelta p (r249Deep u b b w) (r249Deep u b b (c::w)) x) = _
    rw [ih,← p3net_delta_chain]

theorem p3net_other_child_read (p u : N) (b c d : TreeN)
    (hd : TreeN.PathLT d (r248Arity b)) (hn : d ≠ c) (x : H p) :
    P p (A (S u d) b) (p3gpEdge p u b c x) = P p (A (S u d) b) x := by
  unfold p3gpEdge
  rw [omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_down _ _ _ (p3gp_anchor_le u b d hd),
    p3net_child_cross_zero _ _ _ _ _ hn,p3gp_difference_zero_right]

def p3netLocalCore (p u : N) (b : TreeN) : List (Child (r248Arity b)) → H p → H p
  | [], x => P p (A u b) x
  | c::cs, x => p3gpEdge p u b c.idx (p3netLocalCore p u b cs x)

theorem p3net_core_parent (p u : N) (b : TreeN) (cs : List (Child (r248Arity b))) (x : H p) :
    P p (A u b) (p3netLocalCore p u b cs x) = p3netLocalCore p u b cs x := by
  cases cs with
  | nil => exact omegaHaarCompletion_reminimize_idem _ _ _
  | cons c cs => exact p3gp_parent_absorbs p u b c.idx c.lt _

theorem p3net_core_child (p u : N) (b : TreeN) (cs : List (Child (r248Arity b)))
    (d : Child (r248Arity b)) (hd : InL d cs) (x : H p) :
    P p (A (S u d.idx) b) (p3netLocalCore p u b cs x) = Z p := by
  induction cs with
  | nil => cases hd
  | cons c cs ih =>
    change P p (A (S u d.idx) b) (p3gpEdge p u b c.idx (p3netLocalCore p u b cs x)) = _
    by_cases h : d.idx = c.idx
    · rw [h]
      exact p3gp_child_zero p u b c.idx c.lt _
    · rw [p3net_other_child_read p u b c.idx d.idx d.lt h]
      rcases hd with hd | hd
      · exact (h (congrArg Child.idx hd)).elim
      · exact ih hd

theorem p3net_core_fixed (p u : N) (b : TreeN) (cs : List (Child (r248Arity b))) (x : H p) :
    p3netLocalCore p u b cs x = x ↔
      P p (A u b) x = x ∧ ∀ c, InL c cs → P p (A (S u c.idx) b) x = Z p := by
  constructor
  · intro hx
    refine ⟨?_,fun c hc => ?_⟩
    · exact (congrArg (P p (A u b)) hx.symm).trans ((p3net_core_parent p u b cs x).trans hx)
    · exact (congrArg (P p (A (S u c.idx) b)) hx.symm).trans (p3net_core_child p u b cs c hc x)
  · rintro ⟨hx,hs⟩
    induction cs with
    | nil => exact hx
    | cons c cs ih =>
      change p3gpEdge p u b c.idx (p3netLocalCore p u b cs x) = x
      rw [ih (fun d hd => hs d (Or.inr hd))]
      exact (p3gp_fixed_iff p u b c.idx c.lt x).mpr ⟨hx,hs c (Or.inl rfl)⟩

def p3netNodeCore (p u : N) (b : TreeN) (x : H p) : H p :=
  p3netLocalCore p u b (Child.enum (r248Arity b)) x

theorem p3net_node_core_iff (p u : N) (b : TreeN) (x : H p) :
    p3netNodeCore p u b x = x ↔
      P p (A u b) x = x ∧ ∀ c : Child (r248Arity b), P p (A (S u c.idx) b) x = Z p := by
  unfold p3netNodeCore
  rw [p3net_core_fixed]
  exact ⟨fun h => ⟨h.1,fun c => h.2 c (Child.mem_enum _ c)⟩,
    fun h => ⟨h.1,fun c _ => h.2 c⟩⟩

theorem p3net_node_core_idem (p u : N) (b : TreeN) (x : H p) :
    p3netNodeCore p u b (p3netNodeCore p u b x) = p3netNodeCore p u b x :=
  (p3net_node_core_iff p u b _).mpr
    ⟨p3net_core_parent p u b _ x,fun c => p3net_core_child p u b _ c (Child.mem_enum _ c) x⟩

theorem p3net_equal_stage_profile_zero (u : N) (b : TreeN) (w : R248Word b) :
    r249Profile u b b (TreeN.le_refl b) w = Z u := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective u
  rw [omegaHaarCompletion_zero_pinned,← omegaHaarCompletion_pair_self_zero,r249_profile_self]
  rw [r249C_energy_regroup,add_neg_cancel,zero_mul,mul_zero,mul_zero,TreeR.ofQ_zero]

theorem p3net_root_detail_child_zero (u : N) (b : TreeN) (c : Child (r248Arity b))
    (a : TreeN → QStar) (ha : FinSum.sumC (r248Arity b) (fun d => a d.idx) = 𝟘) :
    P u (A (S u c.idx) b) (r249Block u b [] a) = Z u := by
  have he := r249_Q_ancestor u b b (TreeN.le_refl b) [] c [] a ha
  change _ = omegaHaarCompletion_scale u _ (r249Profile u b b (TreeN.le_refl b) [c]) at he
  rw [p3net_equal_stage_profile_zero] at he
  refine he.trans ?_
  apply omegaHaarCompletion_pair_ext u
  intro w
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem p3net_root_detail_common (u : N) (b : TreeN)
    (a : TreeN → QStar) (ha : FinSum.sumC (r248Arity b) (fun d => a d.idx) = 𝟘) :
    p3netNodeCore u u b (r249Block u b [] a) = r249Block u b [] a :=
  (p3net_node_core_iff u u b _).mpr
    ⟨r228_block_fixed _ _ _ _,fun c => p3net_root_detail_child_zero u b c a ha⟩

theorem p3net_core_contains_unit (u : N) (b : TreeN) :
    ∃ x : H u, p3netNodeCore u u b x = x ∧ ip u x x = 𝟙 := by
  let c := r252CFirst b
  exact ⟨r249Eval u b [] c,p3net_root_detail_common u b _ (r249_amp_balanced b c),r249_eval_unit u b [] c⟩

theorem p3net_core_root_tests_complete (u : N) (b : TreeN) (x : H u)
    (hx : p3netNodeCore u u b x = x)
    (ht : ∀ a : TreeN → QStar, FinSum.sumC (r248Arity b) (fun c => a c.idx) = 𝟘 →
      ip u x (r249Block u b [] a) = 𝟘) :
    x = Z u := by
  obtain ⟨hp,hc⟩ := (p3net_node_core_iff u u b x).mp hx
  apply r249_zero_of_block_orth u b x hp
  intro w a ha
  rcases r228_word_empty_or_suffix w with rfl | ⟨v,c,rfl⟩
  · exact ht a ha
  · have hf := r249_block_below_fixed u b b (TreeN.le_refl b) [c] v a ha
    change P u (A (S u c.idx) b) (r249Block u b (appL v [c]) a) = _ at hf
    have he := omegaHaarCompletion_reminimize_selfAdjoint u (A (S u c.idx) b) x
      (r249Block u b (appL v [c]) a)
    rw [hc c,hf,omegaHaarCompletion_pair_zero_left] at he
    exact he.symm

theorem p3net_unremoved_child (p u : N) (b : TreeN) (cs : List (Child (r248Arity b)))
    (d : Child (r248Arity b)) (hd : ¬ InL d cs) (x : H p) :
    P p (A (S u d.idx) b) (p3netLocalCore p u b cs x) = P p (A (S u d.idx) b) x := by
  induction cs with
  | nil => exact omegaHaarCompletion_reminimize_nested_down _ _ _ (p3gp_anchor_le u b d.idx d.lt) _
  | cons c cs ih =>
    change P p (A (S u d.idx) b) (p3gpEdge p u b c.idx (p3netLocalCore p u b cs x)) = _
    rw [p3net_other_child_read p u b c.idx d.idx d.lt (fun eq => hd (Or.inl (Child.ext eq)))]
    exact ih (fun h => hd (Or.inr h))

def p3netChildSum (p u : N) (b : TreeN) : List (Child (r248Arity b)) → H p → H p
  | [], _ => Z p
  | c::cs, x => ad p (P p (A (S u c.idx) b) x) (p3netChildSum p u b cs x)

theorem p3net_core_partition (p u : N) (b : TreeN) (cs : List (Child (r248Arity b)))
    (hc : NodupL cs) (x : H p) :
    P p (A u b) x = ad p (p3netLocalCore p u b cs x) (p3netChildSum p u b cs x) := by
  induction cs with
  | nil => exact (omegaHaarCompletion_add_zero _ _).symm
  | cons c cs ih =>
    change P p (A u b) x = ad p (p3gpEdge p u b c.idx (p3netLocalCore p u b cs x))
      (ad p (P p (A (S u c.idx) b) x) (p3netChildSum p u b cs x))
    unfold p3gpEdge
    rw [p3net_core_parent,p3net_unremoved_child p u b cs c hc.1]
    apply omegaHaarCompletion_pair_ext p
    intro w
    have he := congrArg (ip p w) (ih hc.2)
    rw [omegaHaarCompletion_pair_add_right] at he
    rw [he,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_difference_right,add_assoc,
      ← add_assoc (-(ip p w (P p (A (S u c.idx) b) x))),neg_add_cancel,zero_add]

theorem p3net_node_partition (p u : N) (b : TreeN) (x : H p) :
    P p (A u b) x = ad p (p3netNodeCore p u b x)
      (p3netChildSum p u b (Child.enum (r248Arity b)) x) :=
  p3net_core_partition p u b _ (Child.nodup_enum _) x

theorem p3net_sibling_pair_zero (p u : N) (b c d : TreeN) (hn : c ≠ d) (x y : H p) :
    ip p (P p (A (S u c) b) x) (P p (A (S u d) b) y) = 𝟘 := by
  rw [omegaHaarCompletion_reminimize_selfAdjoint,p3net_child_cross_zero _ _ _ _ _ hn,
    omegaHaarCompletion_pair_zero_right]

theorem p3net_core_child_pair_zero (p u : N) (b : TreeN)
    (c : Child (r248Arity b)) (x y : H p) :
    ip p (p3netNodeCore p u b x) (P p (A (S u c.idx) b) y) = 𝟘 := by
  rw [← omegaHaarCompletion_reminimize_selfAdjoint]
  have he := p3net_core_child p u b (Child.enum (r248Arity b)) c (Child.mem_enum _ c) x
  change P p (A (S u c.idx) b) (p3netNodeCore p u b x) = _ at he
  rw [he,omegaHaarCompletion_pair_zero_left]

theorem p3net_stage_sectors_commute (p u v : N) (b : TreeN) (x : H p) :
    P p (A u b) (P p (A v b) x) = P p (A v b) (P p (A u b) x) := by
  rcases r251_reach_or_not u v (r248Arity b) with h | h
  · have hle : OmegaHaarAnchorLE (A v b) (A u b) := ⟨TreeN.le_refl _,h⟩
    rw [omegaHaarCompletion_reminimize_nested_up _ _ _ hle,
      omegaHaarCompletion_reminimize_nested_down _ _ _ hle]
  · rcases r251_reach_or_not v u (r248Arity b) with h' | h'
    · have hle : OmegaHaarAnchorLE (A u b) (A v b) := ⟨TreeN.le_refl _,h'⟩
      rw [omegaHaarCompletion_reminimize_nested_up _ _ _ hle,
        omegaHaarCompletion_reminimize_nested_down _ _ _ hle]
    · rw [omegaHaarCompletion_reminimize_disjoint_zero _ _ _ _ (r251_disjoint_of_no_reach (A u b) (A v b) h h'),
        omegaHaarCompletion_reminimize_disjoint_zero _ _ _ _ (r251_disjoint_of_no_reach (A v b) (A u b) h' h)]

theorem p3net_stage_complements_commute (p u v r s : N) (b : TreeN) (x : H p) :
    p3netDelta p (A u b) (A v b) (p3netDelta p (A r b) (A s b) x) =
    p3netDelta p (A r b) (A s b) (p3netDelta p (A u b) (A v b) x) := by
  unfold p3netDelta
  simp only [omegaHaarCompletion_reminimize_difference]
  rw [p3net_stage_sectors_commute p u r,p3net_stage_sectors_commute p u s,
    p3net_stage_sectors_commute p v r,p3net_stage_sectors_commute p v s]
  apply omegaHaarCompletion_pair_ext p
  intro w
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  rw [add_assoc,add_assoc,← add_assoc (-(ip p w (P p (A s b) (P p (A u b) x)))),
    add_comm (-(ip p w (P p (A s b) (P p (A u b) x)))),add_assoc]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3net_delta_symm
#print axioms LocalStar.Rootless.p3net_delta_chain
#print axioms LocalStar.Rootless.p3net_nested_disjoint
#print axioms LocalStar.Rootless.p3net_chain_pair_zero
#print axioms LocalStar.Rootless.p3net_nested_disjoint_reverse
#print axioms LocalStar.Rootless.p3net_edge_through_node
#print axioms LocalStar.Rootless.p3net_child_cross_zero
#print axioms LocalStar.Rootless.p3net_sibling_visible_in_complement
#print axioms LocalStar.Rootless.p3net_sibling_product
#print axioms LocalStar.Rootless.p3net_sibling_complements_commute
#print axioms LocalStar.Rootless.p3net_path_telescope
#print axioms LocalStar.Rootless.p3net_other_child_read
#print axioms LocalStar.Rootless.p3net_core_parent
#print axioms LocalStar.Rootless.p3net_core_child
#print axioms LocalStar.Rootless.p3net_core_fixed
#print axioms LocalStar.Rootless.p3net_node_core_iff
#print axioms LocalStar.Rootless.p3net_node_core_idem
#print axioms LocalStar.Rootless.p3net_equal_stage_profile_zero
#print axioms LocalStar.Rootless.p3net_root_detail_child_zero
#print axioms LocalStar.Rootless.p3net_root_detail_common
#print axioms LocalStar.Rootless.p3net_core_contains_unit
#print axioms LocalStar.Rootless.p3net_core_root_tests_complete
#print axioms LocalStar.Rootless.p3net_unremoved_child
#print axioms LocalStar.Rootless.p3net_core_partition
#print axioms LocalStar.Rootless.p3net_node_partition
#print axioms LocalStar.Rootless.p3net_sibling_pair_zero
#print axioms LocalStar.Rootless.p3net_core_child_pair_zero
#print axioms LocalStar.Rootless.p3net_stage_sectors_commute
#print axioms LocalStar.Rootless.p3net_stage_complements_commute
