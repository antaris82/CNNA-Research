import Phase3_0149.ComplementWordResponse

open CSR CRing TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reflection
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "sc" => omegaHaarCompletion_scale
local notation "ip" => omegaHaarCompletion_pair
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "W" => R248Word
local notation "two" => omegaRealTwo

def p3wlPrimitiveList (u : N) {b : TreeN} : W b → List OmegaHaarAnchorIndex
  | [] => []
  | c::w => A (p3wlEndpoint u (c::w)) b :: A (p3wlEndpoint u w) b :: p3wlPrimitiveList u w

def p3wlEvalLetters (p : N) : List OmegaHaarAnchorIndex → H p → H p
  | [], x => x
  | a::w, x => R p a (p3wlEvalLetters p w x)

def p3wlTwice : TreeN → TreeN
  | [] => TreeN.zero
  | _::n => TreeN.succ (TreeN.succ (p3wlTwice n))

theorem p3wl_primitive_count (u : N) {b : TreeN} (w : W b) :
    Word.depth (p3wlPrimitiveList u w) = p3wlTwice (Word.depth w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change TreeN.succ (TreeN.succ (Word.depth (p3wlPrimitiveList u w))) =
      TreeN.succ (TreeN.succ (p3wlTwice (Word.depth w)))
    rw [ih]

theorem p3wl_word_cancels_to_endpoints (p u : N) {b : TreeN} (w : W b) (x : H p) :
    p3wlEvalLetters p (p3wlPrimitiveList u w) x =
      R p (A (p3wlEndpoint u w) b) (R p (A u b) x) := by
  induction w with
  | nil => exact (omegaHaarCompletion_reflection_involution _ _ _).symm
  | cons c w ih =>
    change R p (A (p3wlEndpoint u (c::w)) b)
      (R p (A (p3wlEndpoint u w) b) (p3wlEvalLetters p (p3wlPrimitiveList u w) x)) = _
    rw [ih,omegaHaarCompletion_reflection_involution]

theorem p3wl_endpoints_distinct (u : N) {b : TreeN} (w : W b) (hn : w ≠ []) :
    A (p3wlEndpoint u w) b ≠ A u b := by
  intro he
  have hh : p3wlEndpoint u w = p3wlEndpoint u ([] : W b) :=
    congrArg OmegaHaarAnchorIndex.root he
  exact hn (omegaSelectedWordNode_injective _ _ _ _ hh)

theorem p3wl_endpoint_reflects_complement (p : N) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE d a) (x : H p) :
    R p d (R p a x) = D p x (sc p two (p3netDelta p a d x)) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  have hp : P p d (R p a x) = D p (sc p two (P p d x)) (P p d x) := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_nested_down _ _ _ h]
  rw [omegaHaarCompletion_pair_reflection_right,hp,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_reflection_right]
  unfold p3netDelta
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_right]
  let a' := ip p y (P p a x)
  let d' := ip p y (P p d x)
  let x' := ip p y x
  change two * (two*d' + -d') + -(two*a' + -x') = x' + -(two*(a' + -d'))
  have hTwo (s : TreeR QStar) : two * s + -s = s := by
    rw [omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]
  rw [hTwo,neg_add,neg_neg,left_distrib,mul_neg,neg_add,neg_neg]
  rw [← add_assoc (two*d') (-(two*a')) x',
    add_comm (two*d'+ -(two*a')) x',add_comm (two*d') (-(two*a'))]

theorem p3wl_operational_bridge (p u : N) {b : TreeN} (w : W b) (x : H p) :
    p3wlEvalLetters p (p3wlPrimitiveList u w) x =
      D p x (sc p two (p3wlAddEdges p u x (p3wlEdgeAddresses w))) := by
  rw [p3wl_word_cancels_to_endpoints,p3wl_list_generates_response]
  have h : OmegaHaarAnchorLE (A (p3wlEndpoint u w) b) (A u b) :=
    ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨w,rfl⟩⟩
  exact p3wl_endpoint_reflects_complement p _ _ h x

theorem p3wl_nonempty_response_not_identity (p u : N) {b : TreeN} (w : W b) (hn : w ≠ []) :
    ¬ ∀ x : H p, p3wlEvalLetters p (p3wlPrimitiveList u w) x = x := by
  intro hi
  apply p3wl_endpoints_distinct u w hn
  apply r252C_reflection_injective p
  intro x
  have he := hi (R p (A u b) x)
  rw [p3wl_word_cancels_to_endpoints,omegaHaarCompletion_reflection_involution] at he
  exact he

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3wl_primitive_count
#print axioms LocalStar.Rootless.p3wl_word_cancels_to_endpoints
#print axioms LocalStar.Rootless.p3wl_endpoints_distinct
#print axioms LocalStar.Rootless.p3wl_endpoint_reflects_complement
#print axioms LocalStar.Rootless.p3wl_operational_bridge
#print axioms LocalStar.Rootless.p3wl_nonempty_response_not_identity
