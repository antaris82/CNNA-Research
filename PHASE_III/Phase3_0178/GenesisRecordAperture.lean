import Phase3_0172.GenesisGeometricLabel
import Phase3_0172.GenesisLateralTailModulus
import Phase3_0173.GenesisLateralCaptureLaws

open CSR CRing TreeR ListOps TOField
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "En" => omegaHaarCompletion_energy
local notation "I" => cnnaMemory_iter
local notation "U" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "w" => p3jdSpineWord
local notation "F" => ffBufferRead
local notation "J" => ffTailArm

def ffRecordAperture (p : N) (g : FFLateralSite) (k : TreeN) (x : H p) : H p :=
  D p (P p (F g.node g.arity g.out) x) (P p (J g.node g.arity g.out k) x)

theorem ff_record_age_mode (p : N) (g : FFLateralSite) (n : TreeN) :
    I p (U p g false) (s n) (Y p g o) = X p g n := by
  induction n with
  | nil => exact (ff_lateral_limit_arrows p g o).1
  | cons u n ih =>
    cases u
    change U p g false (I p (U p g false) (s n) (Y p g o)) = X p g (s n)
    rw [ih]
    exact (ff_lateral_limit_arrows p g n).2.1

theorem ff_record_tail_contains_age (p : N) (g : FFLateralSite) (k n : TreeN)
    (hk : TreeN.PathLE k n) : P p (J g.node g.arity g.out k) (X p g n) = X p g n := by
  obtain ⟨j,hj⟩ := TreeN.exists_of_le hk
  rw [TreeN.add_comm] at hj
  have hw : (ffBufferWord g.arity g.out n).tail =
      appL (w g.arity j) (ffBufferWord g.arity g.out k).tail := by
    change appL (w g.arity n) [g.out] = appL (w g.arity j) (appL (w g.arity k) [g.out])
    rw [hj,ff_joint_spine_word_append,appL_assoc]
  unfold ffLateralOut ffBufferMode p3jbBlock
  rw [← omegaHaarCompletion_reminimize_rebase,hw]
  exact congrArg (omegaHaarCompletion_rebase g.node p)
    (r249_block_below_fixed g.node g.arity g.arity (TreeN.le_refl _) _ _ _ (r249_amp_balanced _ _))

theorem ff_record_tail_before_age_dark (p : N) (g : FFLateralSite) (k n : TreeN)
    (hk : TreeN.PathLT n k) : P p (J g.node g.arity g.out k) (X p g n) = Z p := by
  obtain ⟨j,hj⟩ := TreeN.exists_of_lt hk
  have hc : k = (j+TreeN.one)+n := by
    rw [hj,TreeN.add_comm n _,TreeN.add_one]
  let c : Child (r248Arity g.arity) := Child.first (TreeN.zero_lt_succ (s g.arity))
  have hw : (ffBufferWord g.arity g.out k).tail =
      appL (appL (w g.arity j) [c]) (ffBufferWord g.arity g.out n).tail := by
    change appL (w g.arity k) [g.out] =
      appL (appL (w g.arity j) [c]) (appL (w g.arity n) [g.out])
    rw [hc,ff_joint_spine_word_append g.arity (j+TreeN.one) n,
      ff_joint_spine_word_append g.arity j TreeN.one,appL_assoc]
    rfl
  unfold ffLateralOut ffBufferMode p3jbBlock
  rw [← omegaHaarCompletion_reminimize_rebase]
  change omegaHaarCompletion_rebase g.node p
    (P g.node (r249Deep g.node g.arity g.arity (ffBufferWord g.arity g.out k).tail)
      (r249Eval g.node g.arity (ffBufferWord g.arity g.out n).tail (ffBufferWord g.arity g.out n).head)) = _
  rw [hw]
  unfold r249Eval
  rw [p3da_equal_arity_ancestor_block_zero _ _ _ _ _ _ (r249_amp_balanced _ _),r252_rebase_zero]

theorem ff_record_aperture_before_exit (p : N) (g : FFLateralSite) (k n : TreeN)
    (hk : TreeN.PathLT n k) : ffRecordAperture p g k (X p g n) = X p g n := by
  unfold ffRecordAperture
  rw [show P p (F g.node g.arity g.out) (X p g n) = X p g n from
    ff_buffer_read_same p g.node g.arity g.out n,
    ff_record_tail_before_age_dark p g k n hk,p3gp_difference_zero_right]

theorem ff_record_aperture_after_exit (p : N) (g : FFLateralSite) (k n : TreeN)
    (hk : TreeN.PathLE k n) : ffRecordAperture p g k (X p g n) = Z p := by
  unfold ffRecordAperture
  rw [show P p (F g.node g.arity g.out) (X p g n) = X p g n from
    ff_buffer_read_same p g.node g.arity g.out n,ff_record_tail_contains_age p g k n hk]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem ff_record_aperture_energy_after (p : N) (g : FFLateralSite) (k n : TreeN)
    (hk : TreeN.PathLE k n) :
    let y := I p (U p g false) (s n) (Y p g o)
    En p (ffRecordAperture p g k y) = 𝟘 ∧ En p (P p (F g.node g.arity g.out) y) = 𝟙 := by
  dsimp only
  rw [ff_record_age_mode,ff_record_aperture_after_exit p g k n hk,
    show P p (F g.node g.arity g.out) (X p g n) = X p g n from
      ff_buffer_read_same p g.node g.arity g.out n]
  exact ⟨(omegaHaarCompletion_pair_self p _).symm.trans (omegaHaarCompletion_pair_zero_right p _),
    (omegaHaarCompletion_pair_self p _).symm.trans ((ff_buffer_arm_gram p g.node g.arity g.out).1 n)⟩

theorem ff_record_aperture_energy_before (p : N) (g : FFLateralSite) (k n : TreeN)
    (hk : TreeN.PathLT n k) :
    En p (ffRecordAperture p g k (I p (U p g false) (s n) (Y p g o))) = 𝟙 := by
  rw [ff_record_age_mode,ff_record_aperture_before_exit p g k n hk,← omegaHaarCompletion_pair_self]
  exact (ff_buffer_arm_gram p g.node g.arity g.out).1 n

theorem ff_record_single_mode_dark_elsewhere (p : N) (g : FFLateralSite) (j n : TreeN)
    (h : j ≠ n) : B p (X p g j) (I p (U p g false) (s n) (Y p g o)) = 𝟘 := by
  rw [ff_record_age_mode]
  exact (ff_buffer_arm_gram p g.node g.arity g.out).2 j n h

theorem ff_record_tail_fixed_state_small (p : N) (g : FFLateralSite) (x : H p) (e : TreeN) :
    ∃ k, ∀ j, TreeN.PathLE k j → En p (P p (J g.node g.arity g.out j) x) ≤ ofQ (eps (K := QStar) e) := by
  obtain ⟨k,hk⟩ := ff_tail_uniform_sector p x e
  refine ⟨k,fun j hj => hk _ ?_⟩
  change TreeN.PathLT k (ffSideDepth (J (OmegaNode.side g.z g.height g.side g.address) g.arity g.out j).root)
  rw [ff_tail_arm_depth]
  exact TreeN.lt_of_le_of_lt hj (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self j) (TreeN.le_add _ _))

theorem ff_record_tail_moving_state_full (p : N) (g : FFLateralSite) (k : TreeN) :
    let y := I p (U p g false) (s k) (Y p g o)
    En p y = 𝟙 ∧ En p (P p (J g.node g.arity g.out k) y) = 𝟙 := by
  dsimp only
  rw [ff_record_age_mode,ff_record_tail_contains_age p g k k (TreeN.le_refl k)]
  have he : En p (X p g k) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self]
    exact (ff_buffer_arm_gram p g.node g.arity g.out).1 k
  exact ⟨he,he⟩

theorem ff_record_aperture_cuts_nested (g : FFLateralSite) (k : TreeN) :
    OmegaHaarAnchorLE (J g.node g.arity g.out k) (F g.node g.arity g.out) := by
  refine ⟨TreeN.le_refl _,?_⟩
  apply (omegaSelectedWordReach_iff_image o _ _ _).mpr
  refine ⟨w g.arity k,?_⟩
  change omegaDescend o (omegaSelectedWordNode o g.node [g.out])
    (ArityEmbedding.wordOmega (w g.arity k)) =
    omegaSelectedWordNode o g.node (appL (w g.arity k) [g.out])
  exact (omegaSelectedWordNode_appL o g.node (w g.arity k) [g.out]).symm

theorem ff_record_aperture_idempotent (p : N) (g : FFLateralSite) (k : TreeN) (x : H p) :
    ffRecordAperture p g k (ffRecordAperture p g k x) = ffRecordAperture p g k x := by
  have hn := ff_record_aperture_cuts_nested g k
  unfold ffRecordAperture
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_nested_up p _ _ hn,
    omegaHaarCompletion_reminimize_nested_down p _ _ hn,omegaHaarCompletion_reminimize_idem,
    show D p (P p (J g.node g.arity g.out k) x) (P p (J g.node g.arity g.out k) x) = Z p from
      (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,p3gp_difference_zero_right]

theorem ff_record_aperture_selfAdjoint (p : N) (g : FFLateralSite) (k : TreeN) (x y : H p) :
    B p (ffRecordAperture p g k x) y = B p x (ffRecordAperture p g k y) := by
  unfold ffRecordAperture
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_record_age_mode
#print axioms LocalStar.Rootless.ff_record_tail_contains_age
#print axioms LocalStar.Rootless.ff_record_tail_before_age_dark
#print axioms LocalStar.Rootless.ff_record_aperture_before_exit
#print axioms LocalStar.Rootless.ff_record_aperture_after_exit
#print axioms LocalStar.Rootless.ff_record_aperture_energy_after
#print axioms LocalStar.Rootless.ff_record_aperture_energy_before
#print axioms LocalStar.Rootless.ff_record_single_mode_dark_elsewhere
#print axioms LocalStar.Rootless.ff_record_tail_fixed_state_small
#print axioms LocalStar.Rootless.ff_record_tail_moving_state_full
#print axioms LocalStar.Rootless.ff_record_aperture_cuts_nested
#print axioms LocalStar.Rootless.ff_record_aperture_idempotent
#print axioms LocalStar.Rootless.ff_record_aperture_selfAdjoint
