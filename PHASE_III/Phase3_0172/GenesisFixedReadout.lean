import Phase3_0172.GenesisJointAperture
import Phase3_0130.MonotoneDiagonal
import Phase3_0122.SideLayerModulus

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => r181ResponseEval
local notation "I" => cnnaMemory_iter
local notation "W" => ffJointDelayedStep
local notation "F" => ffJointFront
local notation "j" => TreeZ.oneZ
local notation "A" => (fun (t : TreeZ) (b : TreeN) =>
  OmegaHaarAnchorIndex.mk (OmegaNode.spine t) b)

private theorem ff_fixed_le_step (s : TreeZ) : TreeZ.LE s (s+j) := by
  have h := TreeZ.add_le_add_left s (TreeZ.ofN_le_ofN (TreeN.zero_le TreeN.one))
  rw [TreeZ.ofN_zero,TreeZ.ofN_one,add_zero] at h
  exact h

theorem ff_fixed_front_lower (z : TreeZ) (k : TreeN) :
    TreeZ.LE (z + TreeZ.ofN k) (F z k) := by
  induction k with
  | nil =>
    change TreeZ.LE (z + TreeZ.ofN TreeN.zero) z
    rw [TreeZ.ofN_zero,add_zero]
    exact TreeZ.le_refl z
  | cons c k ih =>
    cases c
    change TreeZ.LE (z + TreeZ.ofN (TreeN.succ k)) ((F z k+j)+j)
    rw [← TreeN.add_one,TreeZ.ofN_add,TreeZ.ofN_one,← add_assoc]
    have h := TreeZ.add_le_add_left j ih
    rw [add_comm j (z+TreeZ.ofN k),add_comm j (F z k)] at h
    exact TreeZ.le_trans h (ff_fixed_le_step _)

theorem ff_fixed_front_cofinal (z s : TreeZ) :
    ∃ k : TreeN, TreeZ.LE (s+j) (F z k) := by
  let v := (s+j)+ -z
  refine ⟨v.pos,TreeZ.le_trans ?_ (ff_fixed_front_lower z v.pos)⟩
  have hv : TreeZ.LE v (TreeZ.ofN v.pos) := by
    have h : TreeZ.LE (TreeZ.ofN v.pos + -TreeZ.ofN v.neg) (TreeZ.ofN v.pos) := by
      change TreeZ.NonNeg (TreeZ.ofN v.pos + -(TreeZ.ofN v.pos + -TreeZ.ofN v.neg))
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
      exact TreeZ.nonNeg_ofN _
    rw [← TreeZ.mkZ_eq_sub,TreeZ.mkZ_self] at h
    exact h
  have hh := TreeZ.add_le_add_left z hv
  change TreeZ.LE (z+((s+j)+ -z)) _ at hh
  rw [add_comm (s+j) (-z),← add_assoc,add_neg_cancel,zero_add] at hh
  exact hh

private theorem ff_fixed_step_not_le (s : TreeZ) : ¬ TreeZ.LE (s+j) s := by
  intro h
  have hh := TreeZ.le_antisymm h (ff_fixed_le_step s)
  have he := congrArg (fun v => -s+v) hh
  change -s+(s+j) = -s+s at he
  rw [← add_assoc,neg_add_cancel,zero_add] at he
  exact TreeZ.zero_ne_one he.symm

theorem ff_fixed_side_disjoint (s t : TreeZ) (c : TreeN) (hc : c ≠ TreeN.zero)
    (w : Word TreeN) (b f : TreeN) (h : ¬ TreeZ.LE t s) :
    R251EdgeDisjoint (OmegaHaarAnchorIndex.mk (.side s c hc w) f) (A t b) := by
  intro e
  by_cases hb : omegaBase e.1 = s
  · right
    intro n hn
    obtain ⟨v,hv⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp
      (r251_edge_source_reach (A t b) e n hn)
    change omegaDescend TreeN.zero (.spine t) (ArityEmbedding.wordOmega v) = e.1 at hv
    have hm := omegaBase_descend_mono (.spine t) (ArityEmbedding.wordOmega v)
    rw [hv,hb] at hm
    exact h hm
  · exact Or.inl (fun n => p3dt_side_edge_omitted _ s c hc w rfl e hb n)

theorem ff_fixed_cut_screened (z : TreeZ) (b : TreeN) (a : OmegaHaarAnchorIndex)
    (hba : TreeN.PathLE b a.b) :
    ∃ k : TreeN, (OmegaHaarAnchorLE (A (F z k) b) a ∨ R251EdgeDisjoint a (A (F z k) b)) := by
  obtain ⟨r,f⟩ := a
  change TreeN.PathLE b f at hba
  cases r with
  | spine s =>
    obtain ⟨k,hk⟩ := ff_fixed_front_cofinal z s
    exact ⟨k,Or.inl (p3egHost_spine_le _ _ _ _ (TreeZ.le_trans (ff_fixed_le_step s) hk) hba)⟩
  | side s c hc w =>
    obtain ⟨k,hk⟩ := ff_fixed_front_cofinal z s
    exact ⟨k,Or.inr (ff_fixed_side_disjoint s _ c hc w b f
      (fun h => ff_fixed_step_not_le s (TreeZ.le_trans hk h)))⟩

private theorem ff_fixed_front_back (p : N) (z : TreeZ) (b k d : TreeN) (x : H p)
    (h : P p (A (F z (k+d)) b) x = x) : P p (A (F z k) b) x = x := by
  have hh := omegaHaarCompletion_reminimize_nested_up p _ _ (ff_joint_front_le z b k d) x
  rw [h] at hh
  exact hh

def ffReadoutLowerBound (b : TreeN) : R181ResponseExpr → Prop
  | .unit => True
  | .sector a => TreeN.PathLE b a.b
  | .sum T V => ffReadoutLowerBound b T ∧ ffReadoutLowerBound b V
  | .scale _ T => ffReadoutLowerBound b T
  | .product T V => ffReadoutLowerBound b T ∧ ffReadoutLowerBound b V

theorem ff_fixed_expr_screened (p : N) (z : TreeZ) (b : TreeN) (R : R181ResponseExpr)
    (hr : ffReadoutLowerBound b R) :
    ∃ (k : TreeN) (c : TreeR QStar), ∀ (d : TreeN) (x : H p),
      P p (A (F z (k+d)) b) x = x → E p R x = S p c x := by
  induction R with
  | unit =>
    exact ⟨TreeN.zero,𝟙,fun _ x _ => (omegaHaarCompletion_scale_one p x).symm⟩
  | sector a =>
    obtain ⟨k,hk⟩ := ff_fixed_cut_screened z b a hr
    rcases hk with h | h
    · refine ⟨k,𝟙,fun d x hx => ?_⟩
      have hy := ff_fixed_front_back p z b k d x hx
      have he := omegaHaarCompletion_reminimize_nested_up p _ _ h x
      rw [hy] at he
      change P p a x = _
      rw [he,omegaHaarCompletion_scale_one]
    · refine ⟨k,𝟘,fun d x hx => ?_⟩
      have hy := ff_fixed_front_back p z b k d x hx
      have he := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x h
      rw [hy] at he
      change P p a x = _
      rw [he,omegaHaarCompletion_scale_zero]
  | sum T V ihT ihV =>
    obtain ⟨kt,ct,ht⟩ := ihT hr.1
    obtain ⟨kv,cv,hv⟩ := ihV hr.2
    refine ⟨kt+kv,ct+cv,fun d x hx => ?_⟩
    have ht' : P p (A (F z (kt+(kv+d))) b) x = x := by rw [← TreeN.add_assoc]; exact hx
    have hv' : P p (A (F z (kv+(kt+d))) b) x = x := by
      rw [← TreeN.add_assoc,TreeN.add_comm kv kt]; exact hx
    change omegaHaarCompletion_add p (E p T x) (E p V x) = _
    rw [ht _ _ ht',hv _ _ hv']
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib]
  | scale r T ih =>
    obtain ⟨k,c,h⟩ := ih hr
    refine ⟨k,r*c,fun d x hx => ?_⟩
    change S p r (E p T x) = _
    rw [h d x hx]
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,mul_assoc]
  | product T V ihT ihV =>
    obtain ⟨kt,ct,ht⟩ := ihT hr.1
    obtain ⟨kv,cv,hv⟩ := ihV hr.2
    refine ⟨kt+kv,cv*ct,fun d x hx => ?_⟩
    have ht' : P p (A (F z (kt+(kv+d))) b) x = x := by rw [← TreeN.add_assoc]; exact hx
    have hv' : P p (A (F z (kv+(kt+d))) b) x = x := by
      rw [← TreeN.add_assoc,TreeN.add_comm kv kt]; exact hx
    change E p T (E p V x) = _
    rw [hv _ _ hv',r181ResponseEval_scale,ht _ _ ht']
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,mul_assoc]

theorem ff_fixed_binary_all_arities (R : R181ResponseExpr) :
    ffReadoutLowerBound TreeN.zero R := by
  induction R with
  | unit => exact True.intro
  | sector a => exact TreeN.zero_le a.b
  | sum _ _ h g => exact ⟨h,g⟩
  | scale _ _ h => exact h
  | product _ _ h g => exact ⟨h,g⟩

private theorem ff_fixed_iter_pair (p : N) (z : TreeZ) (b n m k : TreeN) (x y : H p) :
    B p (I p (W p z b n m) k x) (I p (W p z b n m) k y) = B p x y := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    let x' := I p (W p z b n m) k x
    let y' := I p (W p z b n m) k y
    change B p (W p z b n m x') (W p z b n m y') = _
    unfold ffJointDelayedStep
    rw [p3sel_transport_pair,p3sel_transport_pair,ff_joint_gate_pair,ff_joint_gate_pair,ih]

theorem ff_fixed_eventual_read (p : N) (z : TreeZ) (b : TreeN) (R : R181ResponseExpr)
    (hr : ffReadoutLowerBound b R) :
    ∃ (k : TreeN) (c : TreeR QStar), ∀ (n m d : TreeN) (x : H p),
      P p (A z b) x = x →
      let y := I p (W p z b n m) (k+d) x
      B p y (E p R y) = c * B p x x := by
  obtain ⟨k,c,h⟩ := ff_fixed_expr_screened p z b R hr
  refine ⟨k,c,fun n m d x hx => ?_⟩
  let y := I p (W p z b n m) (k+d) x
  change B p y (E p R y) = _
  rw [h d y (ff_joint_all_local_front p z b n m (k+d) x hx),
    omegaHaarCompletion_pair_scale_right,ff_fixed_iter_pair]

theorem ff_fixed_binary_equal_energy_indistinguishable
    (p : N) (z : TreeZ) (R : R181ResponseExpr) :
    ∃ k : TreeN, ∀ (n m d : TreeN) (x y : H p),
      P p (A z TreeN.zero) x = x →
      P p (A z TreeN.zero) y = y →
      B p x x = B p y y →
      let v := I p (W p z TreeN.zero n m) (k+d) x
      let u := I p (W p z TreeN.zero n m) (k+d) y
      B p v (E p R v) = B p u (E p R u) := by
  obtain ⟨k,c,h⟩ := ff_fixed_eventual_read p z TreeN.zero R (ff_fixed_binary_all_arities R)
  refine ⟨k,fun n m d x y hx hy he => ?_⟩
  exact (h n m d x hx).trans ((congrArg (fun r => c*r) he).trans (h n m d y hy).symm)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_fixed_front_lower
#print axioms LocalStar.Rootless.ff_fixed_front_cofinal
#print axioms LocalStar.Rootless.ff_fixed_side_disjoint
#print axioms LocalStar.Rootless.ff_fixed_cut_screened
#print axioms LocalStar.Rootless.ff_fixed_expr_screened
#print axioms LocalStar.Rootless.ff_fixed_binary_all_arities
#print axioms LocalStar.Rootless.ff_fixed_eventual_read
#print axioms LocalStar.Rootless.ff_fixed_binary_equal_energy_indistinguishable
