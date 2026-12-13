import Phase3_0171.GenesisJointGateLaws
import Phase3_0105.Memory
import Phase3_0103.BinaryBlockReadout

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "I" => cnnaMemory_iter
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

def ffCycleGram (p : N) (u : TreeN → H p) : Prop :=
  (∀ i, B p (u i) (u i) = 𝟙) ∧ (∀ i k, i ≠ k → B p (u i) (u k) = 𝟘)

def ffLateralCycle (p : N) (u : TreeN → H p) : TreeN → H p → H p
  | [] => id
  | _::k => fun x => ffJointSwap p (D p (u o) (u (s k))) (ffLateralCycle p u k x)

private theorem ff_cycle_last_ne (k : TreeN) : o ≠ s k := fun h => nomatch h

theorem ff_cycle_external (p : N) (u : TreeN → H p) (l : TreeN) (x : H p)
    (hx : ∀ i, B p (u i) x = 𝟘) : ffLateralCycle p u l x = x := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    change ffJointSwap p (D p (u o) (u (s l))) (ffLateralCycle p u l x) = _
    rw [ih]
    exact ff_joint_swap_pass p _ _ _ (hx o) (hx (s l))

theorem ff_cycle_outside (p : N) (u : TreeN → H p) (h : ffCycleGram p u)
    (l k : TreeN) (hk : TreeN.PathLT l k) : ffLateralCycle p u l (u k) = u k := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    change TreeN.PathLT (s l) k at hk
    change ffJointSwap p (D p (u o) (u (s l))) (ffLateralCycle p u l (u k)) = _
    have hl := TreeN.lt_trans (TreeN.lt_succ_self l) hk
    rw [ih hl]
    exact ff_joint_swap_pass p _ _ _
      (h.2 o k (TreeN.ne_of_lt (TreeN.lt_trans (TreeN.zero_lt_succ l) hk)))
      (h.2 (s l) k (TreeN.ne_of_lt hk))

private theorem ff_cycle_swap_norm (p : N) (u : TreeN → H p) (h : ffCycleGram p u) (l : TreeN) :
    B p (D p (u o) (u (s l))) (D p (u o) (u (s l))) = 𝟙+𝟙 := by
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,h.1,h.1,
    h.2 _ _ (ff_cycle_last_ne l),h.2 _ _ (Ne.symm (ff_cycle_last_ne l))]
  rw [neg_zero,add_zero,zero_add,neg_neg]

private theorem ff_cycle_swap_left (p : N) (u : TreeN → H p) (h : ffCycleGram p u) (l : TreeN) :
    ffJointSwap p (D p (u o) (u (s l))) (u o) = u (s l) :=
  ff_joint_swap_left p _ _ (h.1 _) (h.2 _ _ (Ne.symm (ff_cycle_last_ne l)))

private theorem ff_cycle_swap_right (p : N) (u : TreeN → H p) (h : ffCycleGram p u) (l : TreeN) :
    ffJointSwap p (D p (u o) (u (s l))) (u (s l)) = u o := by
  let d := D p (u o) (u (s l))
  let V := ffJointSwap p d
  change V (u (s l)) = u o
  have hh : V (u o) = u (s l) := ff_cycle_swap_left p u h l
  calc
    V (u (s l)) = V (V (u o)) := congrArg V hh.symm
    _ = u o := by
      apply omegaHaarCompletion_pair_ext p
      intro x
      change B p x (ffJointSwap p d (ffJointSwap p d (u o))) = _
      rw [ff_joint_swap_selfAdjoint]
      exact ff_joint_swap_pair p d x (u o) (ff_cycle_swap_norm p u h l)

theorem ff_cycle_top (p : N) (u : TreeN → H p) (h : ffCycleGram p u) (l : TreeN) :
    ffLateralCycle p u l (u l) = u o := by
  cases l with
  | nil => rfl
  | cons c l =>
    cases c
    change ffJointSwap p (D p (u o) (u (s l))) (ffLateralCycle p u l (u (s l))) = _
    rw [ff_cycle_outside p u h l (s l) (TreeN.lt_succ_self l),ff_cycle_swap_right p u h l]

theorem ff_cycle_advance (p : N) (u : TreeN → H p) (h : ffCycleGram p u)
    (l k : TreeN) (hk : TreeN.PathLT k l) : ffLateralCycle p u l (u k) = u (s k) := by
  induction l with
  | nil => exact False.elim (TreeN.not_lt_zero k hk)
  | cons c l ih =>
    cases c
    change TreeN.PathLT k (s l) at hk
    change ffJointSwap p (D p (u o) (u (s l))) (ffLateralCycle p u l (u k)) = _
    rcases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hk) with he | hl
    · rw [he,ff_cycle_top p u h l,ff_cycle_swap_left p u h l]
    · rw [ih hl]
      apply ff_joint_swap_pass
      · exact h.2 _ _ (ff_cycle_last_ne k)
      · exact h.2 _ _ (Ne.symm (TreeN.ne_of_lt (TreeN.PathLT.succ_lt UnitChild.only UnitChild.only hl)))

theorem ff_cycle_pair_preserved (p : N) (u : TreeN → H p) (h : ffCycleGram p u)
    (l : TreeN) (x y : H p) :
    B p (ffLateralCycle p u l x) (ffLateralCycle p u l y) = B p x y := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    change B p (ffJointSwap p (D p (u o) (u (s l))) (ffLateralCycle p u l x))
      (ffJointSwap p (D p (u o) (u (s l))) (ffLateralCycle p u l y)) = _
    rw [ff_joint_swap_pair p _ _ _ (ff_cycle_swap_norm p u h l),ih]


local notation "c₀" => (fun b : TreeN => (Child.first (TreeN.zero_lt_succ (TreeN.succ b)) : Child (r248Arity b)))
local notation "w" => p3jdSpineWord
local notation "child" => (fun (v : N) (c : TreeN) => omegaStep TreeN.zero v c)
local notation "Q" => OmegaHaarAnchorIndex.mk

def ffLateralMode (p v : N) (b n : TreeN) : H p :=
  omegaHaarCompletion_rebase v p (r249Eval v b (w b n) (c₀ b))

def ffLateralRead (v : N) (b : TreeN) : OmegaHaarAnchorIndex :=
  r249Deep v b b [c₀ b]

theorem ff_lateral_gram (p v : N) (b : TreeN) : ffCycleGram p (ffLateralMode p v b) := by
  constructor
  · intro j
    unfold ffLateralMode
    rw [r252_rebase_pair,r249_eval_unit]
  · intro n m h
    unfold ffLateralMode
    rw [r252_rebase_pair]
    apply r249_block_pair_distinct
    · exact r249_amp_balanced _ _
    · exact r249_amp_balanced _ _
    · intro he
      have hh := congrArg Word.depth he
      rw [p3jd_word_depth,p3jd_word_depth] at hh
      exact h hh

theorem ff_lateral_parent_fixed (p v : N) (b n : TreeN) :
    P p (Q v b) (ffLateralMode p v b n) = ffLateralMode p v b n := by
  unfold ffLateralMode
  rw [← omegaHaarCompletion_reminimize_rebase,r249_eval_fixed]

theorem ff_lateral_initial_dark (p v : N) (b : TreeN) :
    P p (ffLateralRead v b) (ffLateralMode p v b o) = Z p := by
  unfold ffLateralRead ffLateralMode
  rw [← omegaHaarCompletion_reminimize_rebase]
  have h := p3da_equal_arity_ancestor_block_zero v b [] (c₀ b) [] _
    (r249_amp_balanced b (c₀ b))
  change P v (r249Deep v b b [c₀ b]) (r249Eval v b [] (c₀ b)) = Z v at h
  change omegaHaarCompletion_rebase v p (P v (r249Deep v b b [c₀ b])
    (r249Eval v b [] (c₀ b))) = Z p
  rw [h,r252_rebase_zero]

private theorem ff_lateral_word_right (b n : TreeN) :
    w b (s n) = appL (w b n) [c₀ b] := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change c₀ b :: w b (s n) = c₀ b :: appL (w b n) [c₀ b]
    rw [ih]

theorem ff_lateral_written_fixed (p v : N) (b n : TreeN) :
    P p (ffLateralRead v b) (ffLateralMode p v b (s n)) = ffLateralMode p v b (s n) := by
  unfold ffLateralRead ffLateralMode
  rw [← omegaHaarCompletion_reminimize_rebase,ff_lateral_word_right]
  exact congrArg (omegaHaarCompletion_rebase v p)
    (r249_block_below_fixed v b b (TreeN.le_refl _) [c₀ b] (w b n) _ (r249_amp_balanced _ _))

theorem ff_lateral_cross_pair (p v : N) (b c d i k : TreeN) (hc : c ≠ d) :
    B p (ffLateralMode p (child v c) b i) (ffLateralMode p (child v d) b k) = 𝟘 :=
  cnna111_disjoint_fixed_pair p _ _ (cnna111_sibling_anchors_disjoint v b c d hc) _ _
    (ff_lateral_parent_fixed p _ b i) (ff_lateral_parent_fixed p _ b k)

theorem ff_lateral_cross_read (p v : N) (b c d i : TreeN) (hc : c ≠ d) :
    P p (ffLateralRead (child v c) b) (ffLateralMode p (child v d) b i) = Z p := by
  let x := ffLateralMode p (child v d) b i
  have hd := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x
    (cnna111_sibling_anchors_disjoint v b c d hc)
  rw [ff_lateral_parent_fixed] at hd
  have he : OmegaHaarAnchorLE (ffLateralRead (child v c) b) (Q (child v c) b) :=
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[c₀ b],rfl⟩⟩
  have hh := omegaHaarCompletion_reminimize_nested_down p _ _ he x
  rw [hd,omegaHaarCompletion_reminimize_zero] at hh
  exact hh.symm

def ffLateralDual (p v : N) (b c d l : TreeN) (x : H p) : H p :=
  ffLateralCycle p (ffLateralMode p (child v c) b) l
    (ffLateralCycle p (ffLateralMode p (child v d) b) l x)

theorem ff_lateral_dual_left (p v : N) (b c d l k : TreeN) (hc : c ≠ d) :
    ffLateralDual p v b c d l (ffLateralMode p (child v c) b k) =
    ffLateralCycle p (ffLateralMode p (child v c) b) l (ffLateralMode p (child v c) b k) := by
  unfold ffLateralDual
  rw [ff_cycle_external p _ _ _ (fun i => ff_lateral_cross_pair p v b d c i k (Ne.symm hc))]

theorem ff_lateral_dual_right (p v : N) (b c d l k : TreeN) (hc : c ≠ d) :
    ffLateralDual p v b c d l (ffLateralMode p (child v d) b k) =
    ffLateralCycle p (ffLateralMode p (child v d) b) l (ffLateralMode p (child v d) b k) := by
  unfold ffLateralDual
  apply ff_cycle_external
  rcases TreeN.lt_or_eq_or_gt k l with h | h | h
  · rw [ff_cycle_advance p _ (ff_lateral_gram p _ b) _ _ h]
    exact fun i => ff_lateral_cross_pair p v b c d i _ hc
  · rw [h,ff_cycle_top p _ (ff_lateral_gram p _ b)]
    exact fun i => ff_lateral_cross_pair p v b c d i _ hc
  · rw [ff_cycle_outside p _ (ff_lateral_gram p _ b) _ _ h]
    exact fun i => ff_lateral_cross_pair p v b c d i _ hc

private theorem ff_lateral_iter_left (p v : N) (b c d l k : TreeN) (hc : c ≠ d)
    (hk : TreeN.PathLE k l) :
    I p (ffLateralDual p v b c d l) k (ffLateralMode p (child v c) b o) =
      ffLateralMode p (child v c) b k := by
  induction k with
  | nil => rfl
  | cons h k ih =>
    cases h
    change TreeN.PathLE (s k) l at hk
    change ffLateralDual p v b c d l
      (I p (ffLateralDual p v b c d l) k (ffLateralMode p (child v c) b o)) = _
    have hl := TreeN.lt_of_succ_le hk
    rw [ih (TreeN.le_of_lt hl),ff_lateral_dual_left p v b c d l k hc,
      ff_cycle_advance p _ (ff_lateral_gram p _ b) _ _ hl]
    rfl

private theorem ff_lateral_iter_right (p v : N) (b c d l k : TreeN) (hc : c ≠ d)
    (hk : TreeN.PathLE k l) :
    I p (ffLateralDual p v b c d l) k (ffLateralMode p (child v d) b o) =
      ffLateralMode p (child v d) b k := by
  induction k with
  | nil => rfl
  | cons h k ih =>
    cases h
    change TreeN.PathLE (s k) l at hk
    change ffLateralDual p v b c d l
      (I p (ffLateralDual p v b c d l) k (ffLateralMode p (child v d) b o)) = _
    have hl := TreeN.lt_of_succ_le hk
    rw [ih (TreeN.le_of_lt hl),ff_lateral_dual_right p v b c d l k hc,
      ff_cycle_advance p _ (ff_lateral_gram p _ b) _ _ hl]
    rfl

theorem ff_lateral_two_label_read (p v : N) (b c d l k : TreeN) (hc : c ≠ d)
    (hk : TreeN.PathLE (s k) l) :
    let V := ffLateralDual p v b c d l
    let x := I p V (s k) (ffLateralMode p (child v c) b o)
    let y := I p V (s k) (ffLateralMode p (child v d) b o)
    P p (ffLateralRead (child v c) b) x = x ∧ P p (ffLateralRead (child v d) b) x = Z p ∧
    P p (ffLateralRead (child v c) b) y = Z p ∧ P p (ffLateralRead (child v d) b) y = y := by
  dsimp only
  rw [ff_lateral_iter_left p v b c d l (s k) hc hk,
    ff_lateral_iter_right p v b c d l (s k) hc hk]
  exact ⟨ff_lateral_written_fixed p _ b k,ff_lateral_cross_read p v b d c _ (Ne.symm hc),
    ff_lateral_cross_read p v b c d _ hc,ff_lateral_written_fixed p _ b k⟩

theorem ff_lateral_both_return (p v : N) (b c d l : TreeN) (hc : c ≠ d) :
    let V := ffLateralDual p v b c d l
    I p V (s l) (ffLateralMode p (child v c) b o) = ffLateralMode p (child v c) b o ∧
    I p V (s l) (ffLateralMode p (child v d) b o) = ffLateralMode p (child v d) b o := by
  dsimp only
  constructor
  · change ffLateralDual p v b c d l (I p (ffLateralDual p v b c d l) l
      (ffLateralMode p (child v c) b o)) = _
    rw [ff_lateral_iter_left p v b c d l l hc (TreeN.le_refl l),
      ff_lateral_dual_left p v b c d l l hc,ff_cycle_top p _ (ff_lateral_gram p _ b)]
  · change ffLateralDual p v b c d l (I p (ffLateralDual p v b c d l) l
      (ffLateralMode p (child v d) b o)) = _
    rw [ff_lateral_iter_right p v b c d l l hc (TreeN.le_refl l),
      ff_lateral_dual_right p v b c d l l hc,ff_cycle_top p _ (ff_lateral_gram p _ b)]


local notation "E" => r181ResponseEval
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add

def ffLateralDyad (p v : N) (b i k : TreeN) : R181ResponseExpr :=
  p3jbBlockDyad p (Q v b) ⟨c₀ b,w b i⟩ ⟨c₀ b,w b k⟩

private theorem ff_lateral_dyad (p v : N) (b i k : TreeN) (x : H p) :
    E p (ffLateralDyad p v b i k) x = p3jrDyad p (ffLateralMode p v b i) (ffLateralMode p v b k) x :=
  p3jb_block_dyad p _ _ _ x

def ffLateralDelta (p v : N) (b k : TreeN) : R181ResponseExpr :=
  .sum (ffLateralDyad p v b o o) (.scale (-𝟙) (ffLateralDyad p v b k o))

private theorem ff_lateral_delta (p v : N) (b k : TreeN) (x : H p) :
    E p (ffLateralDelta p v b k) x =
      p3jrDyad p (D p (ffLateralMode p v b o) (ffLateralMode p v b k)) (ffLateralMode p v b o) x := by
  change A p (E p (ffLateralDyad p v b o o) x) (S p (-𝟙) (E p (ffLateralDyad p v b k o) x)) = _
  rw [ff_lateral_dyad,ff_lateral_dyad]
  unfold p3jrDyad
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    left_distrib,mul_neg,neg_mul,one_mul]

def ffLateralSwapExpr (p v : N) (b k : TreeN) : R181ResponseExpr :=
  let T := ffLateralDelta p v b k
  .sum .unit (.scale (-𝟙) (.product T (r181ResponseStar T)))

theorem ff_lateral_swap_generated (p v : N) (b k : TreeN) (x : H p) :
    E p (ffLateralSwapExpr p v b k) x =
      ffJointSwap p (D p (ffLateralMode p v b o) (ffLateralMode p v b k)) x := by
  let T := ffLateralDelta p v b k
  let a := ffLateralMode p v b o
  let d := D p a (ffLateralMode p v b k)
  change A p x (S p (-𝟙) (E p T (E p (r181ResponseStar T) x))) = ffJointSwap p d x
  rw [p3jr_star_dyad p T d a (ff_lateral_delta p v b k),ff_lateral_delta p v b k]
  unfold ffJointSwap p3jrDyad
  rw [omegaHaarCompletion_pair_scale_right]
  have h : B p a a = 𝟙 := (ff_lateral_gram p v b).1 o
  rw [h,mul_one]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

def ffLateralCycleExpr (p v : N) (b : TreeN) : TreeN → R181ResponseExpr
  | [] => .unit
  | _::l => .product (ffLateralSwapExpr p v b (s l)) (ffLateralCycleExpr p v b l)

theorem ff_lateral_cycle_generated (p v : N) (b l : TreeN) (x : H p) :
    E p (ffLateralCycleExpr p v b l) x = ffLateralCycle p (ffLateralMode p v b) l x := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    change E p (ffLateralSwapExpr p v b (s l)) (E p (ffLateralCycleExpr p v b l) x) = _
    rw [ih,ff_lateral_swap_generated]
    rfl

theorem ff_lateral_dual_generated (p v : N) (b c d l : TreeN) (x : H p) :
    E p (.product (ffLateralCycleExpr p (child v c) b l) (ffLateralCycleExpr p (child v d) b l)) x =
      ffLateralDual p v b c d l x := by
  change E p (ffLateralCycleExpr p (child v c) b l) (E p (ffLateralCycleExpr p (child v d) b l) x) = _
  rw [ff_lateral_cycle_generated,ff_lateral_cycle_generated]
  rfl

theorem ff_lateral_dual_pair_preserved (p v : N) (b c d l : TreeN) (x y : H p) :
    B p (ffLateralDual p v b c d l x) (ffLateralDual p v b c d l y) = B p x y := by
  unfold ffLateralDual
  rw [ff_cycle_pair_preserved p _ (ff_lateral_gram p _ b),
    ff_cycle_pair_preserved p _ (ff_lateral_gram p _ b)]

theorem ff_lateral_branch_inside (p v : N) (b c n : TreeN) (hc : TreeN.PathLT c (r248Arity b)) :
    P p (Q v b) (ffLateralMode p (child v c) b n) = ffLateralMode p (child v c) b n := by
  let x := ffLateralMode p (child v c) b n
  have h := omegaHaarCompletion_reminimize_nested_up p _ _ (p3gp_anchor_le v b c hc) x
  rw [ff_lateral_parent_fixed] at h
  exact h

theorem ff_lateral_nonzero_spine_base (z : TreeZ) (b c : TreeN) (hc : c ≠ o) :
    omegaBase (Q (child (OmegaNode.spine z) c) b).root = z ∧
      omegaBase (ffLateralRead (child (OmegaNode.spine z) c) b).root = z := by
  have h : child (OmegaNode.spine z) c = OmegaNode.side z c hc [] := by
    change (if h : c = o then OmegaNode.spine (z+TreeZ.oneZ) else OmegaNode.side z c h []) = _
    rw [dite_eq_right hc]
  rw [h]
  exact ⟨rfl,rfl⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cycle_external
#print axioms LocalStar.Rootless.ff_cycle_outside
#print axioms LocalStar.Rootless.ff_cycle_top
#print axioms LocalStar.Rootless.ff_cycle_advance
#print axioms LocalStar.Rootless.ff_cycle_pair_preserved
#print axioms LocalStar.Rootless.ff_lateral_gram
#print axioms LocalStar.Rootless.ff_lateral_parent_fixed
#print axioms LocalStar.Rootless.ff_lateral_initial_dark
#print axioms LocalStar.Rootless.ff_lateral_written_fixed
#print axioms LocalStar.Rootless.ff_lateral_cross_pair
#print axioms LocalStar.Rootless.ff_lateral_cross_read
#print axioms LocalStar.Rootless.ff_lateral_dual_left
#print axioms LocalStar.Rootless.ff_lateral_dual_right
#print axioms LocalStar.Rootless.ff_lateral_two_label_read
#print axioms LocalStar.Rootless.ff_lateral_both_return
#print axioms LocalStar.Rootless.ff_lateral_swap_generated
#print axioms LocalStar.Rootless.ff_lateral_cycle_generated
#print axioms LocalStar.Rootless.ff_lateral_dual_generated
#print axioms LocalStar.Rootless.ff_lateral_dual_pair_preserved
#print axioms LocalStar.Rootless.ff_lateral_branch_inside
#print axioms LocalStar.Rootless.ff_lateral_nonzero_spine_base
