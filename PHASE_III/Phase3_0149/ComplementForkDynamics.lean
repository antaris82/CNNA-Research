import Phase3_0149.ComplementReflectionWords

open CSR CRing TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "ip" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "sc" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "ng" => omegaHaarCompletion_neg
local notation "two" => omegaRealTwo

def p3fdStageWord (b : TreeN) (w : List N) : List OmegaHaarAnchorIndex :=
  w.map (fun u => A u b)

theorem p3fd_sector_reflection_commute (p u v : N) (b : TreeN) (x : H p) :
    P p (A u b) (R p (A v b) x) = R p (A v b) (P p (A u b) x) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    p3net_stage_sectors_commute p u v b]

theorem p3fd_reflections_commute (p u v : N) (b : TreeN) (x : H p) :
    R p (A u b) (R p (A v b) x) = R p (A v b) (R p (A u b) x) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_reflection_right p (A u b) y (R p (A v b) x),
    omegaHaarCompletion_pair_reflection_right p (A v b) y (R p (A u b) x),
    p3fd_sector_reflection_commute p u v b,
    p3fd_sector_reflection_commute p v u b,
    omegaHaarCompletion_pair_reflection_right p (A v b) y (P p (A u b) x),
    omegaHaarCompletion_pair_reflection_right p (A u b) y (P p (A v b) x),
    omegaHaarCompletion_pair_reflection_right p (A v b) y x,
    omegaHaarCompletion_pair_reflection_right p (A u b) y x,
    p3net_stage_sectors_commute p v u b]
  simp only [left_distrib,mul_neg,neg_add,neg_neg]
  let q := two * (two * ip p y (P p (A u b) (P p (A v b) x)))
  let s := -(two * ip p y (P p (A u b) x))
  let t := -(two * ip p y (P p (A v b) x))
  change (q+s)+(t+ip p y x) = (q+t)+(s+ip p y x)
  rw [add_assoc q s,add_assoc q t,add_left_comm s t]

theorem p3fd_stage_word_commutes (p u : N) (b : TreeN) (w : List N) (x : H p) :
    P p (A u b) (p3wlEvalLetters p (p3fdStageWord b w) x) =
      p3wlEvalLetters p (p3fdStageWord b w) (P p (A u b) x) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    change P p (A u b) (R p (A v b) (p3wlEvalLetters p (p3fdStageWord b w) x)) =
      R p (A v b) (p3wlEvalLetters p (p3fdStageWord b w) (P p (A u b) x))
    rw [p3fd_sector_reflection_commute,ih]

theorem p3fd_word_isometry (p : N) (w : List OmegaHaarAnchorIndex) (x y : H p) :
    ip p (p3wlEvalLetters p w x) (p3wlEvalLetters p w y) = ip p x y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ip p (R p a (p3wlEvalLetters p w x)) (R p a (p3wlEvalLetters p w y)) = _
    rw [omegaHaarCompletion_reflection_pair,ih]

theorem p3fd_stage_word_preserves_sector_energy (p u : N) (b : TreeN) (w : List N) (x : H p) :
    let y := p3wlEvalLetters p (p3fdStageWord b w) x
    ip p (P p (A u b) y) (P p (A u b) y) = ip p (P p (A u b) x) (P p (A u b) x) := by
  dsimp only
  rw [p3fd_stage_word_commutes,p3fd_word_isometry]

def p3fdForkWord (u v : N) : List OmegaHaarAnchorIndex :=
  let m := (p3wlLocalArms u v).meet
  p3wlPrimitiveList m (p3wlArmsRight u v) ++ p3wlPrimitiveList m (p3wlArmsLeft u v)

theorem p3fd_eval_append (p : N) (s t : List OmegaHaarAnchorIndex) (x : H p) :
    p3wlEvalLetters p (s++t) x = p3wlEvalLetters p s (p3wlEvalLetters p t x) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (R p a) ih

theorem p3fd_fork_cancels_to_endpoints (p u v : N) (x : H p) :
    let b := p3wlArmsStage u v
    p3wlEvalLetters p (p3fdForkWord u v) x = R p (A v b) (R p (A u b) x) := by
  let m := (p3wlLocalArms u v).meet
  let b := p3wlArmsStage u v
  change p3wlEvalLetters p (p3wlPrimitiveList m (p3wlArmsRight u v) ++
    p3wlPrimitiveList m (p3wlArmsLeft u v)) x = _
  rw [p3fd_eval_append,p3wl_word_cancels_to_endpoints,p3wl_word_cancels_to_endpoints,
    p3wl_arms_left_endpoint,p3wl_arms_right_endpoint,
    p3fd_reflections_commute p m u b,omegaHaarCompletion_reflection_involution]

theorem p3fd_disjoint_reflection_read (p : N) (a d : OmegaHaarAnchorIndex)
    (h : R251EdgeDisjoint a d) (x : H p) :
    P p a (R p d x) = ng p (P p a x) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_disjoint_zero _ _ _ _ h]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,omegaHaarCompletion_pair_neg_right]

theorem p3fd_fork_read_signs (p u v : N) (x : H p)
    (huv : ¬ OmegaInCone TreeN.zero u v) (hvu : ¬ OmegaInCone TreeN.zero v u) :
    let b := p3wlArmsStage u v
    let y := p3wlEvalLetters p (p3fdForkWord u v) x
    P p (A u b) y = ng p (P p (A u b) x) ∧
    P p (A v b) y = ng p (P p (A v b) x) := by
  let b := p3wlArmsStage u v
  have hn (a d : N) (h : ¬ OmegaInCone TreeN.zero a d) :
      ¬ OmegaSelectedWordReach TreeN.zero a (r248Arity b) d := by
    intro he
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image _ _ _ _).mp he
    exact h ⟨ArityEmbedding.wordOmega w,hw⟩
  have hd := r251_disjoint_of_no_reach (A u b) (A v b) (hn u v huv) (hn v u hvu)
  have he : R251EdgeDisjoint (A v b) (A u b) := fun e => Or.symm (hd e)
  change P p (A u b) (p3wlEvalLetters p (p3fdForkWord u v) x) = _ ∧
    P p (A v b) (p3wlEvalLetters p (p3fdForkWord u v) x) = _
  rw [p3fd_fork_cancels_to_endpoints]
  constructor
  · rw [p3fd_disjoint_reflection_read _ _ _ hd,omegaHaarCompletion_reminimize_reflection]
  · rw [omegaHaarCompletion_reminimize_reflection,p3fd_disjoint_reflection_read _ _ _ he]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3fd_sector_reflection_commute
#print axioms LocalStar.Rootless.p3fd_reflections_commute
#print axioms LocalStar.Rootless.p3fd_stage_word_commutes
#print axioms LocalStar.Rootless.p3fd_word_isometry
#print axioms LocalStar.Rootless.p3fd_stage_word_preserves_sector_energy
#print axioms LocalStar.Rootless.p3fd_eval_append
#print axioms LocalStar.Rootless.p3fd_fork_cancels_to_endpoints
#print axioms LocalStar.Rootless.p3fd_disjoint_reflection_read
#print axioms LocalStar.Rootless.p3fd_fork_read_signs
