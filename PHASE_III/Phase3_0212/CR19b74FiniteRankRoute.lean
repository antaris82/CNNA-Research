import Phase3_0172.GenesisLateralNamed
import Phase3_0172.GenesisLateralNormObstruction
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/c4f65dd8ec6c4b23bd53700c4919ba74/FiniteRankRoute.lean, body verbatim; integrated as native module Phase3_0212.CR19b74FiniteRankRoute.

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => omegaHaarCompletion_commutator
local notation "L" => ffLateralLimit

private theorem cl104_cut_commutator_swap (p : N) (a d : OmegaHaarAnchorIndex) (x : H p) :
    C p a d x = omegaHaarCompletion_neg p (C p d a x) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right, neg_add,neg_neg,add_comm]

private theorem cl104_cut_commutator_span_cross (p : N) (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) :
    ∃ u v : H p, ∀ x : H p, ∃ r t : TreeR QStar, C p a d x = A p (S p r u) (S p t v) := by
  obtain ⟨F⟩ := r252_cross_rank_at p a d h
  refine ⟨F.U, r252V F, fun x => ?_⟩
  exact (r252_C_image F (C p a d x)).mp ⟨x,rfl⟩

private theorem cl104_cut_commutator_span_zero (p : N) (a d : OmegaHaarAnchorIndex)
    (h : ∀ x : H p, P p a (P p d x) = P p d (P p a x)) :
    ∃ u v : H p, ∀ x : H p, ∃ r t : TreeR QStar, C p a d x = A p (S p r u) (S p t v) := by
  refine ⟨Z p, Z p, fun x => ⟨𝟘,𝟘,?_⟩⟩
  unfold omegaHaarCompletion_commutator
  rw [h x,(omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem cl104_cut_commutator_span (p : N) (a d : OmegaHaarAnchorIndex) :
    ∃ u v : H p, ∀ x : H p, ∃ r t : TreeR QStar, C p a d x = A p (S p r u) (S p t v) := by
  rcases r251_sector_cases a d with h | h | h | h | h
  · apply cl104_cut_commutator_span_zero
    intro x
    rw [omegaHaarCompletion_reminimize_nested_up p a d h,
      omegaHaarCompletion_reminimize_nested_down p a d h]
  · apply cl104_cut_commutator_span_zero
    intro x
    rw [omegaHaarCompletion_reminimize_nested_up p d a h,
      omegaHaarCompletion_reminimize_nested_down p d a h]
  · apply cl104_cut_commutator_span_zero
    intro x
    rw [omegaHaarCompletion_reminimize_disjoint_zero p a d x h,
      omegaHaarCompletion_reminimize_disjoint_zero p d a x (fun e => (h e).symm)]
  · exact cl104_cut_commutator_span_cross p a d h
  · obtain ⟨u,v,hv⟩ := cl104_cut_commutator_span_cross p d a h
    refine ⟨u,v,fun x => ?_⟩
    obtain ⟨r,t,hx⟩ := hv x
    refine ⟨-r,-t,?_⟩
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [cl104_cut_commutator_swap p a d x,hx,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    simp only [omegaHaarCompletion_pair_scale_right,neg_add,neg_mul]

theorem cl104_lateral_skew_forward_band (p : N) (g : FFLateralSite) (j : TreeN) :
    B p (ffLateralOut p g (s (s j)))
      (D p (L p g false (ffLateralOut p g (s j)))
        (L p g true (ffLateralOut p g (s j)))) = 𝟙 := by
  have hh := ff_buffer_arm_gram p g.node g.arity g.out
  rw [(ff_lateral_limit_arrows p g (s j)).2.1,(ff_lateral_limit_arrows p g j).2.2.2.2.1,
    omegaHaarCompletion_pair_difference_right]
  change B p (ffBufferMode p g.node g.arity (ffBufferWord g.arity g.out (s (s j))))
      (ffBufferMode p g.node g.arity (ffBufferWord g.arity g.out (s (s j)))) +
    -B p (ffBufferMode p g.node g.arity (ffBufferWord g.arity g.out (s (s j))))
      (ffBufferMode p g.node g.arity (ffBufferWord g.arity g.out j)) = 𝟙
  rw [hh.1,hh.2 _ _ (Ne.symm (TreeN.ne_of_lt
    (TreeN.lt_trans (TreeN.lt_succ_self j) (TreeN.lt_succ_self (s j))))),neg_zero,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_cut_commutator_span
#print axioms LocalStar.Rootless.cl104_lateral_skew_forward_band
