import Rootless_Global.G34ConfluentTranslationCovariance
import Phase3_0113.FixedArityWords
import RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252C_ReflectionInjectivity

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless
open Energy FTree Ground

local notation "O" => OmegaNode TreeN.zero
local notation "tau" => omegaTranslate TreeN.zero
local notation "S" => omegaStep TreeN.zero
local notation "pa" => omegaParent TreeN.zero
local notation "pit" => omegaParentIter TreeN.zero
local notation "inc" => omegaIncoming TreeN.zero

def p3selLabelMap (f : O → O) : Prop := ∀ v c, f (S v c) = S (f v) c

theorem p3sel_label_parent (f : O → O) (hf : p3selLabelMap f) (v : O) :
    f (pa v) = pa (f v) := by
  have h := hf (pa v) (inc v)
  rw [omegaStep_parent] at h
  have h' := congrArg pa h
  rw [omegaParent_step] at h'
  exact h'.symm

theorem p3sel_label_incoming (f : O → O) (hf : p3selLabelMap f) (v : O) :
    inc (f v) = inc v := by
  have h := hf (pa v) (inc v)
  rw [omegaStep_parent] at h
  have h' := congrArg inc h
  rw [omegaIncoming_step] at h'
  exact h'

theorem p3sel_label_parent_iter (f : O → O) (hf : p3selLabelMap f) (v : O) (n : TreeN) :
    f (pit v n) = pit (f v) n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change f (pa (pit v n)) = pa (pit (f v) n)
    rw [p3sel_label_parent f hf,ih]

theorem p3sel_side_depth_parent (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) (w : Word TreeN) :
    pit (.side z c hc w) (Word.depth w) = .side z c hc [] := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change pit (S (.side z c hc w) d) (TreeN.succ (Word.depth w)) = _
    rw [omegaParentIter_step]
    exact ih

theorem p3sel_spine_past_incoming (z : TreeZ) (n : TreeN) :
    inc (pit (.spine z) n) = TreeN.zero := by
  have h : ∃ t, pit (.spine z) n = .spine t := by
    induction n with
    | nil => exact ⟨z,rfl⟩
    | cons c n ih =>
      cases c
      obtain ⟨t,ht⟩ := ih
      refine ⟨t + -TreeZ.oneZ,?_⟩
      change pa (pit (.spine z) n) = _
      rw [ht]
      rfl
  obtain ⟨t,ht⟩ := h
  rw [ht]
  rfl

theorem p3sel_spine_of_zero_past (v : O) (h : ∀ n : TreeN, inc (pit v n) = TreeN.zero) :
    ∃ t, v = .spine t := by
  cases v with
  | spine z => exact ⟨z,rfl⟩
  | side z c hc w =>
    have hb := h (Word.depth w)
    rw [p3sel_side_depth_parent] at hb
    exact (hc hb).elim

theorem p3sel_label_map_determined (f g : O → O) (hf : p3selLabelMap f) (hg : p3selLabelMap g)
    (u : O) (hu : f u = g u) (v : O) : f v = g v := by
  obtain ⟨a,ha,hv⟩ := omega_shared_past u v
  obtain ⟨w,hw⟩ := hv
  have hdesc (F : O → O) (hF : p3selLabelMap F) (s : O) (q : Word TreeN) :
      F (omegaDescend TreeN.zero s q) = omegaDescend TreeN.zero (F s) q := by
    induction q with
    | nil => rfl
    | cons b q ih =>
      change F (S (omegaDescend TreeN.zero s q) b) = S (omegaDescend TreeN.zero (F s) q) b
      rw [hF,ih]
  obtain ⟨q,hq⟩ := ha
  have hbase : f a = g a := by
    have hh := congrArg (fun x => pit x (Word.depth q)) hu
    rw [← hq,hdesc f hf,hdesc g hg,omegaParentIter_descend,omegaParentIter_descend] at hh
    exact hh
  rw [← hw,hdesc f hf,hdesc g hg,hbase]

theorem p3sel_label_map_classification (f : O → O) (hf : p3selLabelMap f) :
    ∃ t : TreeZ, ∀ v, f v = tau t v := by
  obtain ⟨t,ht⟩ := p3sel_spine_of_zero_past (f (.spine TreeZ.zeroZ)) (fun n => by
    rw [← p3sel_label_parent_iter f hf,p3sel_label_incoming f hf,p3sel_spine_past_incoming])
  refine ⟨t,p3sel_label_map_determined f (tau t) hf (omegaTranslate_step TreeN.zero t) (.spine TreeZ.zeroZ) ?_⟩
  rw [ht]
  change OmegaNode.spine t = OmegaNode.spine (TreeZ.zeroZ + t)
  rw [TreeZ.zero_add']

theorem p3sel_side_descend_base (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) (u w : Word TreeN) :
    omegaDescend TreeN.zero (.side z c hc u) w = .side z c hc (w ++ u) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change S (omegaDescend TreeN.zero (.side z c hc u) w) d = _ 
    rw [ih]
    rfl

theorem p3sel_side_cone_base (z z' : TreeZ) (c d : TreeN)
    (hc : c ≠ TreeN.zero) (hd : d ≠ TreeN.zero) (u v : Word TreeN)
    (h : OmegaInCone TreeN.zero (.side z c hc u) (.side z' d hd v)) :
    z = z' := by
  obtain ⟨w,hw⟩ := h
  rw [p3sel_side_descend_base] at hw
  exact congrArg omegaBase hw

theorem p3sel_shift_side_not_forward (t z : TreeZ) (c : TreeN)
    (hc : c ≠ TreeN.zero) (u : Word TreeN) (ht : t ≠ TreeZ.zeroZ) :
    ¬ OmegaInCone TreeN.zero (.side z c hc u) (tau t (.side z c hc u)) := by
  intro h
  have he : z = z + t := p3sel_side_cone_base z (z+t) c c hc hc u u h
  exact ht (CRing.add_left_cancel (he.symm.trans (CSR.add_zero z).symm))

theorem p3sel_forward_label_map_identity (f : O → O) (hf : p3selLabelMap f)
    (h : ∀ v, OmegaInCone TreeN.zero v (f v)) (v : O) : f v = v := by
  obtain ⟨t,ht⟩ := p3sel_label_map_classification f hf
  let c := TreeN.one
  have hc : c ≠ TreeN.zero := TreeN.succ_ne_zero _
  let u : O := .side TreeZ.zeroZ c hc []
  have hu := h u
  rw [ht u] at hu
  have he : TreeZ.zeroZ = TreeZ.zeroZ + t :=
    p3sel_side_cone_base TreeZ.zeroZ (TreeZ.zeroZ+t) c c hc hc [] [] hu
  rw [TreeZ.zero_add'] at he
  rw [ht v,← he]
  cases v with
  | spine z =>
    change OmegaNode.spine (z + TreeZ.zeroZ) = OmegaNode.spine z
    exact congrArg OmegaNode.spine (CSR.add_zero z)
  | side z d hd w =>
    change OmegaNode.side (z + TreeZ.zeroZ) d hd w = OmegaNode.side z d hd w
    exact congrArg (fun y => OmegaNode.side y d hd w) (CSR.add_zero z)

theorem p3sel_word_common_upper (w : List OmegaHaarAnchorIndex) :
    ∃ s : OmegaHaarAnchorIndex, ∀ a, InL a w → OmegaHaarAnchorLE a s := by
  induction w with
  | nil => exact ⟨⟨.spine TreeZ.zeroZ,TreeN.zero⟩,fun a h => h.elim⟩
  | cons a w ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨r,ha,hr⟩ := omegaHaarAnchorLE_common a s
    refine ⟨r,fun d hd => ?_⟩
    cases hd with
    | inl he => exact he ▸ ha
    | inr hd => exact omegaHaarAnchorLE_trans d s r (hs d hd) hr

theorem p3sel_aux_has_side_root (s : OmegaHaarAnchorIndex) :
    ∃ (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) (w : Word TreeN), (r252CAux s).root = .side z c hc w := by
  obtain ⟨v,b⟩ := s
  cases v with
  | spine z =>
    have h : r248Arity b ≠ TreeN.zero := TreeN.succ_ne_zero _
    refine ⟨z,r248Arity b,h,[],?_⟩
    change (if h : r248Arity b = TreeN.zero then OmegaNode.spine (z+TreeZ.oneZ)
      else OmegaNode.side z (r248Arity b) h []) = _
    rw [dite_eq_right h]
  | side z c hc w => exact ⟨z,c,hc,r248Arity b :: w,rfl⟩

theorem p3sel_shift_side_disjoint (t : TreeZ) (r : OmegaHaarAnchorIndex)
    (hr : ∃ (z : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero) (w : Word TreeN), r.root = .side z c hc w)
    (ht : t ≠ TreeZ.zeroZ) : R251EdgeDisjoint r (r237TranslateAnchor t r) := by
  obtain ⟨z,c,hc,w,hw⟩ := hr
  apply r251_disjoint_of_no_reach
  · intro h
    obtain ⟨q,hq⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
    apply p3sel_shift_side_not_forward t z c hc w ht
    refine ⟨ArityEmbedding.wordOmega q,?_⟩
    change omegaDescend TreeN.zero r.root (ArityEmbedding.wordOmega q) = tau t r.root at hq
    rw [hw] at hq
    exact hq
  · intro h
    obtain ⟨q,hq⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp h
    change omegaDescend TreeN.zero (tau t r.root) (ArityEmbedding.wordOmega q) = r.root at hq
    rw [hw] at hq
    have he := p3sel_side_cone_base (z+t) z c c hc hc w w ⟨ArityEmbedding.wordOmega q,hq⟩
    exact ht (CRing.add_left_cancel (he.trans (CSR.add_zero z).symm))

section
variable (p : O)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "R" => omegaHaarCompletion_reflection p
local notation "B" => omegaHaarCompletion_pair p
local notation "Z" => omegaHaarCompletion_zero p
local notation "ev" => r181ResponseEval p
local notation "W" => p3dkPrimitiveWordExpr

theorem p3sel_word_leaves_disjoint_sector (r : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (h : ∀ a, InL a w → R251EdgeDisjoint r a) (x : H) :
    P r (ev (W w) x) = ev (W w) (P r x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hd := h a (Or.inl rfl)
    have hc (y : H) : P r (R a y) = R a (P r y) := by
      unfold omegaHaarCompletion_reflection
      rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_disjoint_zero p r a y hd,
        omegaHaarCompletion_reminimize_disjoint_zero p a r y (fun e => (hd e).symm)]
    change P r (ev (r186ReflectionExpr a) (ev (W w) x)) =
      ev (r186ReflectionExpr a) (ev (W w) (P r x))
    rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval,hc,ih (fun d hd => h d (Or.inr hd))]

theorem p3sel_no_primitive_translation (t : TreeZ) (ht : t ≠ TreeZ.zeroZ)
    (w : List OmegaHaarAnchorIndex) :
    ¬ ∀ (r : OmegaHaarAnchorIndex) (x : H),
      ev (W w) (P r x) = P (r237TranslateAnchor t r) (ev (W w) x) := by
  intro hw
  obtain ⟨s,hs⟩ := p3sel_word_common_upper w
  let r := r252CAux s
  have hdis : ∀ a, InL a w → R251EdgeDisjoint r a := by
    intro a ha
    exact r185AnchorDisjoint_down r s r a (omegaHaarAnchorLE_refl r) (hs a ha)
      (fun e => ((r252C_aux_disjoint s) e).symm)
  obtain ⟨x,hx,hn⟩ := r252C_image_vector p r
  have hy : P r (ev (W w) x) = ev (W w) x := by
    rw [p3sel_word_leaves_disjoint_sector p r w hdis x,hx]
  have hz : ev (W w) x = Z := by
    calc
      _ = P (r237TranslateAnchor t r) (ev (W w) x) := (congrArg (ev (W w)) hx).symm.trans (hw r x)
      _ = P (r237TranslateAnchor t r) (P r (ev (W w) x)) := congrArg _ hy.symm
      _ = Z := omegaHaarCompletion_reminimize_disjoint_zero p (r237TranslateAnchor t r) r _
        (fun e => ((p3sel_shift_side_disjoint t r (p3sel_aux_has_side_root s) ht) e).symm)
  have he := p3dk_primitive_word_pair p w x x
  rw [hz,omegaHaarCompletion_pair_zero_left] at he
  exact hn ((omegaHaarCompletion_pair_definite p x).mp he.symm)
end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3sel_label_parent
#print axioms LocalStar.Rootless.p3sel_label_incoming
#print axioms LocalStar.Rootless.p3sel_label_parent_iter
#print axioms LocalStar.Rootless.p3sel_side_depth_parent
#print axioms LocalStar.Rootless.p3sel_spine_past_incoming
#print axioms LocalStar.Rootless.p3sel_spine_of_zero_past
#print axioms LocalStar.Rootless.p3sel_label_map_determined
#print axioms LocalStar.Rootless.p3sel_label_map_classification
#print axioms LocalStar.Rootless.p3sel_side_descend_base
#print axioms LocalStar.Rootless.p3sel_side_cone_base
#print axioms LocalStar.Rootless.p3sel_shift_side_not_forward
#print axioms LocalStar.Rootless.p3sel_forward_label_map_identity
#print axioms LocalStar.Rootless.p3sel_word_common_upper
#print axioms LocalStar.Rootless.p3sel_aux_has_side_root
#print axioms LocalStar.Rootless.p3sel_shift_side_disjoint
#print axioms LocalStar.Rootless.p3sel_word_leaves_disjoint_sector
#print axioms LocalStar.Rootless.p3sel_no_primitive_translation

#print axioms LocalStar.Rootless.p3selLabelMap
