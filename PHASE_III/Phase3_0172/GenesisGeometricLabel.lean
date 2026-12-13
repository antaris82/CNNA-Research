import Phase3_0171.GenesisLocalInlet
import Phase3_0103.BinaryBlockReadout

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "d" => p3jdDefectVector
local notation "w" => p3jdSpineWord
local notation "F" => p3selTransport (-TreeZ.oneZ)
local notation "X" => ffJointDefect
local notation "W" => ffJointDelayedStep
local notation "sib" => (fun z : TreeZ => omegaStep TreeN.zero (OmegaNode.spine z) TreeN.one)
local notation "c₀" => (fun b : TreeN => (Child.first (TreeN.zero_lt_succ (TreeN.succ b)) : Child (r248Arity b)))

def ffJointDepthCut (z : TreeZ) (b t : TreeN) : OmegaHaarAnchorIndex :=
  r249Deep (sib z) b b (w b t)

theorem ff_joint_spine_word_append (b k t : TreeN) :
    w b (k+t) = appL (w b k) (w b t) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change c₀ b :: w b (k+t) = c₀ b :: appL (w b k) (w b t)
    rw [ih]

theorem ff_joint_depth_cut_fixed (p : N) (z : TreeZ) (b t n : TreeN)
    (h : TreeN.PathLE t n) :
    P p (ffJointDepthCut z b t) (d p z b n) = d p z b n := by
  obtain ⟨k,hk⟩ := TreeN.exists_of_le h
  rw [TreeN.add_comm] at hk
  unfold ffJointDepthCut p3jdDefectVector
  rw [← omegaHaarCompletion_reminimize_rebase,hk,ff_joint_spine_word_append]
  exact congrArg (omegaHaarCompletion_rebase (sib z) p)
    (r249_block_below_fixed (sib z) b b (TreeN.le_refl _) (w b t) (w b k) _ (r249_amp_balanced _ _))

theorem ff_joint_depth_cut_dark (p : N) (z : TreeZ) (b t n : TreeN)
    (h : TreeN.PathLT n t) :
    P p (ffJointDepthCut z b t) (d p z b n) = Z p := by
  obtain ⟨k,hk⟩ := TreeN.exists_of_lt h
  have hk' : t = (k+TreeN.one)+n := by
    rw [hk,TreeN.add_comm n _]
    have he : k+TreeN.one = TreeN.succ k := (TreeN.add_succ k TreeN.zero).trans (congrArg TreeN.succ (TreeN.add_zero k))
    rw [he]
  have hw : w b t = appL (appL (w b k) [c₀ b]) (w b n) := by
    rw [hk',ff_joint_spine_word_append b (k+TreeN.one) n,
      ff_joint_spine_word_append b k TreeN.one]
    rfl
  unfold ffJointDepthCut p3jdDefectVector
  rw [← omegaHaarCompletion_reminimize_rebase,hw]
  unfold r249Eval
  rw [p3da_equal_arity_ancestor_block_zero (sib z) b (w b k) (c₀ b) (w b n) _
    (r249_amp_balanced _ _),r252_rebase_zero]

theorem ff_joint_depth_word_energy (p : N) (z : TreeZ) (b t n : TreeN) :
    B p (d p z b n) (P p (ffJointDepthCut z b t) (d p z b n)) =
      if TreeN.PathLE t n then 𝟙 else 𝟘 := by
  by_cases h : TreeN.PathLE t n
  · rw [ff_joint_depth_cut_fixed p z b t n h,ite_eq_left h,p3jd_defect_unit]
  · have hl : TreeN.PathLT n t := by
      rcases TreeN.lt_or_eq_or_gt t n with hs | he | hs
      · exact False.elim (h (TreeN.le_of_lt hs))
      · exact False.elim (h (he ▸ TreeN.le_refl t))
      · exact hs
    rw [ff_joint_depth_cut_dark p z b t n hl,omegaHaarCompletion_pair_zero_right,ite_eq_right h]

theorem ff_joint_depth_read_injective (p : N) (z : TreeZ) (b : TreeN) :
    Function.Injective (fun n t => B p (d p z b n)
      (P p (ffJointDepthCut z b t) (d p z b n))) := by
  intro n m he
  rcases TreeN.lt_or_eq_or_gt n m with h | h | h
  · have hh := congrFun he m
    change B p (d p z b n) (P p (ffJointDepthCut z b m) (d p z b n)) =
      B p (d p z b m) (P p (ffJointDepthCut z b m) (d p z b m)) at hh
    rw [ff_joint_depth_cut_dark p z b m n h,omegaHaarCompletion_pair_zero_right,
      ff_joint_depth_cut_fixed p z b m m (TreeN.le_refl _),p3jd_defect_unit] at hh
    exact False.elim (TreeR.zero_ne_one hh)
  · exact h
  · have hh := congrFun he n
    change B p (d p z b n) (P p (ffJointDepthCut z b n) (d p z b n)) =
      B p (d p z b m) (P p (ffJointDepthCut z b n) (d p z b m)) at hh
    rw [ff_joint_depth_cut_fixed p z b n n (TreeN.le_refl _),p3jd_defect_unit,
      ff_joint_depth_cut_dark p z b n m h,omegaHaarCompletion_pair_zero_right] at hh
    exact False.elim (TreeR.zero_ne_one hh.symm)

theorem ff_joint_depth_no_relabel (p : N) (z : TreeZ) (b : TreeN)
    (V : H p → H p) (f : TreeN → TreeN)
    (hi : ∀ x y, B p (V x) (V y) = B p x y)
    (hc : ∀ t x, P p (ffJointDepthCut z b t) (V x) = V (P p (ffJointDepthCut z b t) x))
    (hf : ∀ n, V (d p z b n) = d p z b (f n)) (n : TreeN) : f n = n := by
  apply ff_joint_depth_read_injective p z b
  funext t
  change B p (d p z b (f n)) (P p (ffJointDepthCut z b t) (d p z b (f n))) =
    B p (d p z b n) (P p (ffJointDepthCut z b t) (d p z b n))
  rw [← hf n,hc,hi]

def ffJointShiftedCut (z : TreeZ) (b t : TreeN) : TreeN → OmegaHaarAnchorIndex
  | [] => ffJointDepthCut z b t
  | _::k => r237TranslateAnchor TreeZ.oneZ (ffJointShiftedCut z b t k)

theorem ff_joint_shifted_cut_covariance (p : N) (z : TreeZ) (b t k : TreeN) (x : H p) :
    P p (ffJointShiftedCut z b t k) (cnnaMemory_iter p (F p) k x) =
      cnnaMemory_iter p (F p) k (P p (ffJointDepthCut z b t) x) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change P p (r237TranslateAnchor TreeZ.oneZ (ffJointShiftedCut z b t k))
      (F p (cnnaMemory_iter p (F p) k x)) =
      F p (cnnaMemory_iter p (F p) k (P p (ffJointDepthCut z b t) x))
    have h := p3sel_transport_covariant (-TreeZ.oneZ) p (ffJointShiftedCut z b t k)
      (cnnaMemory_iter p (F p) k x)
    rw [neg_neg,ih] at h
    exact h.symm

theorem ff_joint_shifted_cut_energy (p : N) (z : TreeZ) (b t n k : TreeN) :
    let v := cnnaMemory_iter p (F p) k (d p z b n)
    B p v (P p (ffJointShiftedCut z b t k) v) =
      if TreeN.PathLE t n then 𝟙 else 𝟘 := by
  have hp (x y : H p) :
      B p (cnnaMemory_iter p (F p) k x) (cnnaMemory_iter p (F p) k y) = B p x y := by
    induction k with
    | nil => rfl
    | cons c k ih =>
      cases c
      change B p (F p (cnnaMemory_iter p (F p) k x)) (F p (cnnaMemory_iter p (F p) k y)) = _
      rw [p3sel_transport_pair,ih]
  dsimp only
  rw [ff_joint_shifted_cut_covariance,hp,ff_joint_depth_word_energy]

private theorem ff_joint_defect_second (p : N) (z : TreeZ) (b a : TreeN) :
    X p z b true a = F p (d p z b a) := by
  change F p (p3arK p z b (d p z b a)) = _
  exact congrArg (F p) (p3jd_defect_fixes p z b a)

theorem ff_joint_same_layer_geometric_contrast (p : N) (z : TreeZ) (b n m a : TreeN)
    (hmn : m ≠ n) (hma : m ≠ a) (hlt : TreeN.PathLT n a) :
    let c := ffJointShiftedCut z b a (TreeN.succ TreeN.two)
    let g := W p z b n m (X p z b false n)
    let u := W p z b n m (X p z b true a)
    B p g (P p c g) = 𝟘 ∧ B p u (P p c u) = 𝟙 := by
  dsimp only
  have hg : W p z b n m (X p z b false n) = F p (F p (F p (d p z b n))) := by
    unfold ffJointDelayedStep
    rw [ff_joint_gate_select,ff_joint_gate_pass p z b m n hmn true,ff_joint_defect_second]
  rw [hg,ff_joint_local_nuisance_output p z b n m a (TreeN.ne_of_lt hlt) hma,
    ff_joint_defect_second]
  constructor
  · have hh := ff_joint_shifted_cut_energy p z b a n (TreeN.succ TreeN.two)
    dsimp only at hh
    rw [ite_eq_right (fun h => TreeN.not_lt_of_le h hlt)] at hh
    exact hh
  · have hh := ff_joint_shifted_cut_energy p z b a a (TreeN.succ TreeN.two)
    dsimp only at hh
    rw [ite_eq_left (TreeN.le_refl a)] at hh
    exact hh

local notation "R" => omegaHaarCompletion_reflection
local notation "M" => omegaHaarCompletion_neg

private theorem ff_joint_reflection_fixed (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (h : P p a x = x) : R p a x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_reflection_right,h,omegaRealTwo_mul_eq_add,
    add_assoc,add_neg_cancel,add_zero]

private theorem ff_joint_reflection_dark (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (h : P p a x = Z p) : R p a x = M p x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_reflection_right,h,omegaHaarCompletion_pair_zero_right,
    mul_zero,zero_add,omegaHaarCompletion_pair_neg_right]

def ffJointDepthPhase (p : N) (z : TreeZ) (b t : TreeN) (x : H p) : H p :=
  R p (ffJointDepthCut z b (TreeN.succ t)) (R p (ffJointDepthCut z b t) x)

theorem ff_joint_depth_phase_exact (p : N) (z : TreeZ) (b t n : TreeN) :
    ffJointDepthPhase p z b t (d p z b n) =
      if n=t then M p (d p z b n) else d p z b n := by
  unfold ffJointDepthPhase
  rcases TreeN.lt_or_eq_or_gt n t with h | h | h
  · have hs := TreeN.lt_trans h (TreeN.lt_succ_self t)
    rw [ff_joint_reflection_dark p _ _ (ff_joint_depth_cut_dark p z b t n h),
      ← ff_joint_reflection_dark p _ _ (ff_joint_depth_cut_dark p z b (TreeN.succ t) n hs),
      omegaHaarCompletion_reflection_involution,ite_eq_right (TreeN.ne_of_lt h)]
  · subst n
    rw [ff_joint_reflection_fixed p _ _ (ff_joint_depth_cut_fixed p z b t t (TreeN.le_refl t)),
      ff_joint_reflection_dark p _ _ (ff_joint_depth_cut_dark p z b (TreeN.succ t) t
        (TreeN.lt_succ_self t)),ite_eq_left rfl]
  · have hs := TreeN.succ_le_of_lt h
    rw [ff_joint_reflection_fixed p _ _ (ff_joint_depth_cut_fixed p z b t n (TreeN.le_of_lt h)),
      ff_joint_reflection_fixed p _ _ (ff_joint_depth_cut_fixed p z b (TreeN.succ t) n hs),
      ite_eq_right (Ne.symm (TreeN.ne_of_lt h))]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_spine_word_append
#print axioms LocalStar.Rootless.ff_joint_depth_cut_fixed
#print axioms LocalStar.Rootless.ff_joint_depth_cut_dark
#print axioms LocalStar.Rootless.ff_joint_depth_word_energy
#print axioms LocalStar.Rootless.ff_joint_depth_read_injective
#print axioms LocalStar.Rootless.ff_joint_depth_no_relabel
#print axioms LocalStar.Rootless.ff_joint_shifted_cut_covariance
#print axioms LocalStar.Rootless.ff_joint_shifted_cut_energy
#print axioms LocalStar.Rootless.ff_joint_same_layer_geometric_contrast
#print axioms LocalStar.Rootless.ff_joint_depth_phase_exact
