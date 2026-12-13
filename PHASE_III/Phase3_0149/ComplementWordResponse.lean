import Phase3_0149.ComplementWordGenesis
import Phase3_0148.ResponseCoreResolution

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "ad" => omegaHaarCompletion_add
local notation "ip" => omegaHaarCompletion_pair
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "S" => omegaStep TreeN.zero
local notation "W" => R248Word

structure P3wlEdgeAddress (b : TreeN) where
  parent : W b
  letter : Child (r248Arity b)

def p3wlEdgeAddresses {b : TreeN} : W b → List (P3wlEdgeAddress b)
  | [] => []
  | c::w => ⟨w,c⟩ :: p3wlEdgeAddresses w

def p3wlEndpoint (u : N) {b : TreeN} (w : W b) : N :=
  omegaSelectedWordNode TreeN.zero u w

theorem p3wl_address_parent (u : N) {b : TreeN} (e : P3wlEdgeAddress b) :
    omegaParent TreeN.zero (p3wlEndpoint u (e.letter::e.parent)) = p3wlEndpoint u e.parent :=
  omegaParent_step _ _ _

theorem p3wl_address_incoming (u : N) {b : TreeN} (e : P3wlEdgeAddress b) :
    omegaIncoming TreeN.zero (p3wlEndpoint u (e.letter::e.parent)) = e.letter.idx :=
  omegaIncoming_step _ _ _

def p3wlEdgeValue (p u : N) {b : TreeN} (x : H p) (e : P3wlEdgeAddress b) : H p :=
  p3gpEdge p (p3wlEndpoint u e.parent) b e.letter.idx x

def p3wlAddEdges (p u : N) {b : TreeN} (x : H p) : List (P3wlEdgeAddress b) → H p
  | [] => Z p
  | e::es => ad p (p3wlAddEdges p u x es) (p3wlEdgeValue p u x e)

theorem p3wl_list_fold (p u : N) {b : TreeN} (w : W b) (x : H p) :
    p3wlAddEdges p u x (p3wlEdgeAddresses w) = p3netPathSum p u b w x := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change ad p (p3wlAddEdges p u x (p3wlEdgeAddresses w))
      (p3gpEdge p (p3wlEndpoint u w) b c.idx x) = _
    rw [ih]
    rfl

theorem p3wl_list_generates_response (p u : N) {b : TreeN} (w : W b) (x : H p) :
    p3wlAddEdges p u x (p3wlEdgeAddresses w) = p3netDelta p (A u b) (A (p3wlEndpoint u w) b) x :=
  (p3wl_list_fold p u w x).trans (p3net_path_telescope p u b w x)

theorem p3wl_list_piece_orthogonal (p u : N) {b : TreeN} (w : W b)
    (c : Child (r248Arity b)) (x y : H p) :
    ip p (p3wlAddEdges p u x (p3wlEdgeAddresses w)) (p3wlEdgeValue p u y ⟨w,c⟩) = 𝟘 := by
  rw [p3wl_list_generates_response]
  have h : OmegaHaarAnchorLE (A (p3wlEndpoint u w) b) (A u b) := by
    refine ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨w,rfl⟩⟩
  exact p3net_chain_pair_zero p (A u b) (A (p3wlEndpoint u w) b)
    (A (S (p3wlEndpoint u w) c.idx) b) h (p3gp_anchor_le _ _ _ c.lt) x y

theorem p3wl_raw_word_response (p u : N) (w : Word TreeN) (x : H p) :
    p3wlAddEdges p u x (p3wlEdgeAddresses (p3wlCompile w)) =
      p3netDelta p (A u (p3goWordStage w))
        (A (omegaDescend TreeN.zero u w) (p3goWordStage w)) x := by
  rw [p3wl_list_generates_response]
  unfold p3wlEndpoint
  rw [p3wl_compile_node]

theorem p3wl_appL_eq_append {α : Type} (s t : List α) : appL s t = s++t := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (List.cons a) ih

def p3wlWalk (u : N) {b : TreeN} (w : W b) : N := p3wlEndpoint u w.reverse

theorem p3wl_walk_append (u : N) {b : TreeN} (s t : W b) :
    p3wlWalk u (s++t) = p3wlWalk (p3wlWalk u s) t := by
  unfold p3wlWalk p3wlEndpoint
  rw [List.reverse_append,← p3wl_appL_eq_append,omegaSelectedWordNode_appL]

theorem p3wl_walk_cons (u : N) {b : TreeN} (c : Child (r248Arity b)) (t : W b) :
    p3wlWalk u (c::t) = p3wlWalk (S u c.idx) t :=
  p3wl_walk_append u [c] t

theorem p3wl_walk_sector (u : N) {b : TreeN} (t : W b) :
    OmegaHaarAnchorLE (A (p3wlWalk u t) b) (A u b) :=
  ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨t.reverse,rfl⟩⟩

theorem p3wl_walk_fork_orthogonal (p u : N) {b : TreeN}
    (c d : Child (r248Arity b)) (s t : W b) (hn : c ≠ d) (x y : H p) :
    ip p (P p (A (p3wlWalk u (c::s)) b) x) (P p (A (p3wlWalk u (d::t)) b) y) = 𝟘 := by
  rw [p3wl_walk_cons,p3wl_walk_cons]
  let X := P p (A (p3wlWalk (S u c.idx) s) b) x
  let Y := P p (A (p3wlWalk (S u d.idx) t) b) y
  have hx : P p (A (S u c.idx) b) X = X :=
    omegaHaarCompletion_reminimize_nested_up _ _ _ (p3wl_walk_sector (S u c.idx) s) _
  have hy : P p (A (S u d.idx) b) Y = Y :=
    omegaHaarCompletion_reminimize_nested_up _ _ _ (p3wl_walk_sector (S u d.idx) t) _
  have he := p3net_sibling_pair_zero p u b c.idx d.idx (fun h => hn (Child.ext h)) X Y
  rw [hx,hy] at he
  exact he

theorem p3wl_computed_fork_orthogonal (p u : N) {b : TreeN} (s t : W b)
    (hl : (p3wlPeel s t).left ≠ []) (hr : (p3wlPeel s t).right ≠ []) (x y : H p) :
    ip p (P p (A (p3wlWalk u s) b) x) (P p (A (p3wlWalk u t) b) y) = 𝟘 := by
  obtain ⟨hs,ht,hsep⟩ := p3wl_peel_spec s t
  let z := p3wlPeel s t
  change s = z.stem++z.left at hs
  change t = z.stem++z.right at ht
  change p3wlSeparated z.left z.right at hsep
  cases hls : z.left with
  | nil => exact (hl hls).elim
  | cons c l =>
    cases hrs : z.right with
    | nil => exact (hr hrs).elim
    | cons d r =>
      rw [hls,hrs] at hsep
      rw [hs,ht,p3wl_walk_append,p3wl_walk_append,hls,hrs]
      exact p3wl_walk_fork_orthogonal p (p3wlWalk u z.stem) c d l r hsep x y

def p3wlArmsStage (u v : N) : TreeN :=
  let z := p3wlLocalArms u v
  p3wlJointStage z.left z.right

def p3wlArmsLeft (u v : N) : W (p3wlArmsStage u v) :=
  let z := p3wlLocalArms u v
  p3wlJointLeft z.left z.right

def p3wlArmsRight (u v : N) : W (p3wlArmsStage u v) :=
  let z := p3wlLocalArms u v
  p3wlJointRight z.left z.right

theorem p3wl_arms_left_endpoint (u v : N) :
    p3wlEndpoint (p3wlLocalArms u v).meet (p3wlArmsLeft u v) = u := by
  let z := p3wlLocalArms u v
  exact (congrArg (omegaDescend TreeN.zero z.meet) (p3wl_joint_left_erases z.left z.right)).trans z.leftCorrect

theorem p3wl_arms_right_endpoint (u v : N) :
    p3wlEndpoint (p3wlLocalArms u v).meet (p3wlArmsRight u v) = v := by
  let z := p3wlLocalArms u v
  exact (congrArg (omegaDescend TreeN.zero z.meet) (p3wl_joint_right_erases z.left z.right)).trans z.rightCorrect

def p3wlArmsValues (p u v : N) (x : H p) : H p × H p :=
  let m := (p3wlLocalArms u v).meet
  (p3wlAddEdges p m x (p3wlEdgeAddresses (p3wlArmsLeft u v)),
    p3wlAddEdges p m x (p3wlEdgeAddresses (p3wlArmsRight u v)))

theorem p3wl_two_arms_fold (p u v : N) (x : H p) :
    let m := (p3wlLocalArms u v).meet
    let b := p3wlArmsStage u v
    p3wlArmsValues p u v x = (p3netDelta p (A m b) (A u b) x,p3netDelta p (A m b) (A v b) x) := by
  unfold p3wlArmsValues
  dsimp only
  rw [p3wl_list_generates_response,p3wl_list_generates_response,
    p3wl_arms_left_endpoint,p3wl_arms_right_endpoint]

theorem p3wl_two_arms_difference (p u v : N) (x : H p) :
    omegaHaarCompletion_difference p (p3wlArmsValues p u v x).2 (p3wlArmsValues p u v x).1 =
      p3netDelta p (A u (p3wlArmsStage u v)) (A v (p3wlArmsStage u v)) x := by
  rw [p3wl_two_arms_fold]
  unfold p3netDelta
  apply omegaHaarCompletion_pair_ext p
  intro y
  simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
  let a := ip p y (P p (A (p3wlLocalArms u v).meet (p3wlArmsStage u v)) x)
  let c := ip p y (P p (A u (p3wlArmsStage u v)) x)
  let d := ip p y (P p (A v (p3wlArmsStage u v)) x)
  change (a+-d)+(-a+c) = c+-d
  rw [add_add_add_comm,add_neg_cancel,zero_add,add_comm (-d) c]

theorem p3wl_sample_split :
    let z := p3wlForkWords ([TreeN.one,TreeN.zero] : Word TreeN)
      [TreeN.succ TreeN.one,TreeN.zero]
    z.stem = [TreeN.zero] ∧ z.left = [TreeN.one] ∧ z.right = [TreeN.succ TreeN.one] :=
  ⟨rfl,rfl,rfl⟩

theorem p3wl_walk_in_cone (u : N) {b : TreeN} (w : W b) :
    OmegaInCone TreeN.zero u (p3wlWalk u w) :=
  ⟨ArityEmbedding.wordOmega w.reverse,rfl⟩

theorem p3wl_walk_branch_meet (m : N) {b : TreeN} (c d : Child (r248Arity b))
    (l r : W b) (hne : c ≠ d) :
    omegaComputedConfluent (p3wlWalk (S m c.idx) l) (p3wlWalk (S m d.idx) r) = m := by
  let L := p3wlWalk (S m c.idx) l
  let R := p3wlWalk (S m d.idx) r
  let a := omegaComputedConfluent L R
  have ha := omegaComputedConfluent_spec L R
  have hL : OmegaInCone TreeN.zero m L := by
    change OmegaInCone TreeN.zero m (p3wlWalk (S m c.idx) l)
    rw [← p3wl_walk_cons]
    exact p3wl_walk_in_cone m (c::l)
  have hR : OmegaInCone TreeN.zero m R := by
    change OmegaInCone TreeN.zero m (p3wlWalk (S m d.idx) r)
    rw [← p3wl_walk_cons]
    exact p3wl_walk_in_cone m (d::r)
  obtain ⟨w,hw⟩ := ha.2.2 m hL hR
  change omegaDescend TreeN.zero m w = a at hw
  cases w with
  | nil => exact hw.symm
  | cons k w =>
    obtain ⟨t,e,he⟩ := r252C_cons_concat k w
    change k::w = t ++ [e] at he
    rw [he,omega_descend_append_one] at hw
    obtain ⟨wL,hwL⟩ := ha.1
    obtain ⟨wR,hwR⟩ := ha.2.1
    have hc : e = c.idx := by
      apply r252C_sibling m e c.idx (wL++t) (ArityEmbedding.wordOmega l.reverse)
      rw [r252C_descend_append,hw]
      exact hwL
    have hd : e = d.idx := by
      apply r252C_sibling m e d.idx (wR++t) (ArityEmbedding.wordOmega r.reverse)
      rw [r252C_descend_append,hw]
      exact hwR
    exact (hne (Child.ext (hc.symm.trans hd))).elim

theorem p3wl_prefix_meet (u : N) {b : TreeN} (w : W b) :
    omegaComputedConfluent u (p3wlWalk u w) = u := by
  have h := omegaComputedConfluent_spec u (p3wlWalk u w)
  exact omegaInCone_antisymm _ _ h.1 (h.2.2 u ⟨[],rfl⟩ (p3wl_walk_in_cone u w))

theorem p3wl_computed_stem_is_meet (u : N) {b : TreeN} (s t : W b) :
    omegaComputedConfluent (p3wlWalk u s) (p3wlWalk u t) =
      p3wlWalk u (p3wlPeel s t).stem := by
  let z := p3wlPeel s t
  obtain ⟨hs,ht,hsep⟩ := p3wl_peel_spec s t
  change s = z.stem++z.left at hs
  change t = z.stem++z.right at ht
  change p3wlSeparated z.left z.right at hsep
  change _ = p3wlWalk u z.stem
  rw [hs,ht,p3wl_walk_append,p3wl_walk_append]
  cases hleft : z.left with
  | nil =>
    exact p3wl_prefix_meet _ _
  | cons c l =>
    cases hright : z.right with
    | nil =>
      rw [omegaComputedConfluent_symmetric]
      exact p3wl_prefix_meet _ _
    | cons d r =>
      rw [hleft,hright] at hsep
      rw [p3wl_walk_cons,p3wl_walk_cons]
      exact p3wl_walk_branch_meet _ c d l r hsep

theorem p3wl_endpoint_append (u : N) {b : TreeN} (s t : W b) :
    p3wlEndpoint u (s++t) = p3wlEndpoint (p3wlEndpoint u t) s := by
  unfold p3wlEndpoint
  rw [← p3wl_appL_eq_append,omegaSelectedWordNode_appL]

theorem p3wl_concatenation_response (p u : N) {b : TreeN} (s t : W b) (x y : H p) :
    p3wlAddEdges p u x (p3wlEdgeAddresses (s++t)) =
      ad p (p3wlAddEdges p u x (p3wlEdgeAddresses t))
        (p3wlAddEdges p (p3wlEndpoint u t) x (p3wlEdgeAddresses s)) ∧
    ip p (p3wlAddEdges p u x (p3wlEdgeAddresses t))
      (p3wlAddEdges p (p3wlEndpoint u t) y (p3wlEdgeAddresses s)) = 𝟘 := by
  let m := p3wlEndpoint u t
  let v := p3wlEndpoint m s
  have hm : OmegaHaarAnchorLE (A m b) (A u b) :=
    ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨t,rfl⟩⟩
  have hv : OmegaHaarAnchorLE (A v b) (A m b) :=
    ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨s,rfl⟩⟩
  constructor
  · rw [p3wl_list_generates_response,p3wl_list_generates_response,p3wl_list_generates_response,
      p3wl_endpoint_append]
    exact p3net_delta_chain p (A u b) (A m b) (A v b) x
  · rw [p3wl_list_generates_response,p3wl_list_generates_response]
    exact p3net_chain_pair_zero p (A u b) (A m b) (A v b) hm hv x y

theorem p3wl_translation_response (p u : N) (t : TreeZ) {b : TreeN} (w : W b) (x : H p) :
    p3selTransport t p (p3wlAddEdges p u x (p3wlEdgeAddresses w)) =
      p3wlAddEdges p (omegaTranslate TreeN.zero (-t) u) (p3selTransport t p x) (p3wlEdgeAddresses w) := by
  rw [p3wl_list_generates_response,p3wl_list_generates_response]
  unfold p3netDelta
  rw [p3gp_transport_difference,p3sel_transport_covariant,p3sel_transport_covariant]
  unfold r237TranslateAnchor p3wlEndpoint
  rw [r237_translate_selected]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3wl_address_parent
#print axioms LocalStar.Rootless.p3wl_address_incoming
#print axioms LocalStar.Rootless.p3wl_list_fold
#print axioms LocalStar.Rootless.p3wl_list_generates_response
#print axioms LocalStar.Rootless.p3wl_list_piece_orthogonal
#print axioms LocalStar.Rootless.p3wl_raw_word_response
#print axioms LocalStar.Rootless.p3wl_walk_append
#print axioms LocalStar.Rootless.p3wl_walk_cons
#print axioms LocalStar.Rootless.p3wl_walk_sector
#print axioms LocalStar.Rootless.p3wl_walk_fork_orthogonal
#print axioms LocalStar.Rootless.p3wl_computed_fork_orthogonal
#print axioms LocalStar.Rootless.p3wl_arms_left_endpoint
#print axioms LocalStar.Rootless.p3wl_arms_right_endpoint
#print axioms LocalStar.Rootless.p3wl_two_arms_fold
#print axioms LocalStar.Rootless.p3wl_two_arms_difference
#print axioms LocalStar.Rootless.p3wl_sample_split
#print axioms LocalStar.Rootless.p3wl_walk_in_cone
#print axioms LocalStar.Rootless.p3wl_walk_branch_meet
#print axioms LocalStar.Rootless.p3wl_prefix_meet
#print axioms LocalStar.Rootless.p3wl_computed_stem_is_meet
#print axioms LocalStar.Rootless.p3wl_endpoint_append
#print axioms LocalStar.Rootless.p3wl_concatenation_response
#print axioms LocalStar.Rootless.p3wl_translation_response
