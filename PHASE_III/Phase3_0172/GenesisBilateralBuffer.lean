import Phase3_0172.GenesisLateralCycle

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "E" => r181ResponseEval
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "I" => cnnaMemory_iter
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "w" => p3jdSpineWord
local notation "Q" => OmegaHaarAnchorIndex.mk
local notation "c₀" => (fun b : TreeN => (Child.first (TreeN.zero_lt_succ (TreeN.succ b)) : Child (r248Arity b)))

def ffBufferMode (p v : N) (b : TreeN) (i : P3jrIndex b) : H p :=
  p3jbBlock p (Q v b) i

def ffBufferSwap (p v : N) (b : TreeN) (i j : P3jrIndex b) : R181ResponseExpr :=
  let a := Q v b
  let T := R181ResponseExpr.sum (p3jbBlockDyad p a i i) (.scale (-𝟙) (p3jbBlockDyad p a j i))
  .sum .unit (.scale (-𝟙) (.product T (r181ResponseStar T)))

theorem ff_buffer_eval_swap (p v : N) (b : TreeN) (i j : P3jrIndex b) (x : H p)
    (hu : B p (ffBufferMode p v b i) (ffBufferMode p v b i) = 𝟙) :
    E p (ffBufferSwap p v b i j) x =
      ffJointSwap p (D p (ffBufferMode p v b i) (ffBufferMode p v b j)) x := by
  let a := Q v b
  let u := ffBufferMode p v b i
  let d := D p u (ffBufferMode p v b j)
  let T := R181ResponseExpr.sum (p3jbBlockDyad p a i i) (.scale (-𝟙) (p3jbBlockDyad p a j i))
  have hd (y : H p) : E p T y = p3jrDyad p d u y := by
    change A p (E p (p3jbBlockDyad p a i i) y) (S p (-𝟙) (E p (p3jbBlockDyad p a j i) y)) = _
    rw [p3jb_block_dyad,p3jb_block_dyad]
    unfold p3jrDyad
    apply omegaHaarCompletion_pair_ext p
    intro g
    simp only [d,u,ffBufferMode,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right]
    rw [left_distrib,mul_neg,neg_mul,one_mul]
  change A p x (S p (-𝟙) (E p T (E p (r181ResponseStar T) x))) = ffJointSwap p d x
  rw [p3jr_star_dyad p T d u hd,hd]
  unfold ffJointSwap p3jrDyad
  rw [omegaHaarCompletion_pair_scale_right,hu,mul_one]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

def ffBufferCycle (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b) : TreeN → R181ResponseExpr
  | [] => .unit
  | _::l => .product (ffBufferSwap p v b (a o) (a (s l))) (ffBufferCycle p v b a l)

local notation "C" => ffBufferCycle
local notation "M" => ffBufferMode

theorem ff_buffer_eval_cycle (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b) (l : TreeN) (x : H p)
    (hg : ffCycleGram p (fun n => M p v b (a n))) :
    E p (C p v b a l) x = ffLateralCycle p (fun n => M p v b (a n)) l x := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    change E p (ffBufferSwap p v b (a o) (a (s l))) (E p (C p v b a l) x) = _
    rw [ih,ff_buffer_eval_swap p v b _ _ _ (hg.1 o)]
    rfl

private theorem ff_buffer_pair_cycle (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b) (l : TreeN)
    (hg : ffCycleGram p (fun n => M p v b (a n))) (x y : H p) :
    B p (E p (C p v b a l) x) (E p (C p v b a l) y) = B p x y := by
  rw [ff_buffer_eval_cycle p v b a l x hg,ff_buffer_eval_cycle p v b a l y hg]
  exact ff_cycle_pair_preserved p _ hg _ _ _

private theorem ff_buffer_back_of_forward (p : N) (T : R181ResponseExpr) (x y : H p)
    (hg : ∀ u v, B p (E p T u) (E p T v) = B p u v)
    (h : E p T x = y) : E p (r181ResponseStar T) y = x := by
  apply omegaHaarCompletion_pair_ext p
  intro u
  rw [← r181ResponseStar_pair,← h,hg]

def ffBufferWord (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) : P3jrIndex b :=
  ⟨c₀ b,appL (w b n) [c]⟩

private def ffBufferEnd {α : Type} : List α → Option α
  | [] => none
  | x::xs => match xs with | [] => some x | _:: _ => ffBufferEnd xs

private theorem ff_buffer_end {α : Type} (x : α) (xs : List α) :
    ffBufferEnd (appL xs [x]) = some x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons h t =>
      change ffBufferEnd (appL (h::t) [x]) = _
      exact ih

private theorem ff_buffer_depth (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    Word.depth (ffBufferWord b c n).tail = s n := by
  induction n with
  | nil => rfl
  | cons h n ih =>
    cases h
    change s (Word.depth (ffBufferWord b c n).tail) = s (s n)
    rw [ih]

theorem ff_buffer_arm_gram (p v : N) (b : TreeN) (c : Child (r248Arity b)) :
    ffCycleGram p (fun n => M p v b (ffBufferWord b c n)) := by
  constructor
  · intro j
    unfold ffBufferMode p3jbBlock
    rw [r252_rebase_pair,r249_eval_unit]
  · intro n m h
    unfold ffBufferMode p3jbBlock
    rw [r252_rebase_pair]
    apply r249_block_pair_distinct
    · exact r249_amp_balanced _ _
    · exact r249_amp_balanced _ _
    · intro he
      have hh := congrArg Word.depth he
      rw [ff_buffer_depth,ff_buffer_depth] at hh
      exact h (List.cons.inj hh).2

theorem ff_buffer_arms_orthogonal (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (hc : c ≠ d)
    (n m : TreeN) :
    B p (M p v b (ffBufferWord b c n)) (M p v b (ffBufferWord b d m)) = 𝟘 := by
  unfold ffBufferMode p3jbBlock
  rw [r252_rebase_pair]
  apply r249_block_pair_distinct
  · exact r249_amp_balanced _ _
  · exact r249_amp_balanced _ _
  · intro he
    have hh := congrArg ffBufferEnd he
    change ffBufferEnd (appL (w b n) [c]) = ffBufferEnd (appL (w b m) [d]) at hh
    rw [ff_buffer_end,ff_buffer_end] at hh
    exact hc (Option.some.inj hh)

def ffBufferStep (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (l : TreeN) : R181ResponseExpr :=
  .product (ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l))
    (.product (C p v b (ffBufferWord b c) l) (r181ResponseStar (C p v b (ffBufferWord b d) l)))


local notation "u" => (fun p v b c k => M p v b (ffBufferWord b c k))
local notation "U" => (fun p v b c d l => E p (ffBufferStep p v b c d l))

private theorem ff_buffer_forward_pass (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : c ≠ d) (l k : TreeN) : E p (C p v b (ffBufferWord b c) l) (u p v b d k) = u p v b d k := by
  rw [ff_buffer_eval_cycle p v b _ l _ (ff_buffer_arm_gram p v b c)]
  exact ff_cycle_external p _ _ _ (fun n => ff_buffer_arms_orthogonal p v b c d h n k)

private theorem ff_buffer_backward_pass (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (h : c ≠ d) (l k : TreeN) :
    E p (r181ResponseStar (C p v b (ffBufferWord b c) l)) (u p v b d k) = u p v b d k :=
  ff_buffer_back_of_forward p _ _ _ (ff_buffer_pair_cycle p v b _ l (ff_buffer_arm_gram p v b c))
    (ff_buffer_forward_pass p v b c d h l k)

private theorem ff_buffer_c_advance (p v : N) (b : TreeN) (c : Child (r248Arity b))
    (l k : TreeN) (h : TreeN.PathLT k l) :
    E p (C p v b (ffBufferWord b c) l) (u p v b c k) = u p v b c (s k) := by
  rw [ff_buffer_eval_cycle p v b _ l _ (ff_buffer_arm_gram p v b c)]
  exact ff_cycle_advance p _ (ff_buffer_arm_gram p v b c) _ _ h

private theorem ff_buffer_c_top (p v : N) (b : TreeN) (c : Child (r248Arity b)) (l : TreeN) :
    E p (C p v b (ffBufferWord b c) l) (u p v b c l) = u p v b c o := by
  rw [ff_buffer_eval_cycle p v b _ l _ (ff_buffer_arm_gram p v b c)]
  exact ff_cycle_top p _ (ff_buffer_arm_gram p v b c) l

private theorem ff_buffer_bridge_norm (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l : TreeN) :
    B p (D p (u p v b c o) (u p v b d l)) (D p (u p v b c o) (u p v b d l)) = 𝟙+𝟙 := by
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,(ff_buffer_arm_gram p v b c).1 o,
    (ff_buffer_arm_gram p v b d).1 l,ff_buffer_arms_orthogonal p v b c d hc,
    ff_buffer_arms_orthogonal p v b d c (Ne.symm hc),neg_zero,add_zero,zero_add,neg_neg]

private theorem ff_buffer_swap_to_out (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l : TreeN) :
    ffJointSwap p (D p (u p v b c o) (u p v b d l)) (u p v b d l) = u p v b c o := by
  let V := ffJointSwap p (D p (u p v b c o) (u p v b d l))
  let x := u p v b c o
  let y := u p v b d l
  have he : V x = y := ff_joint_swap_left p _ _ ((ff_buffer_arm_gram p v b c).1 o)
    (ff_buffer_arms_orthogonal p v b d c (Ne.symm hc) l o)
  calc
    V y = V (V x) := congrArg V he.symm
    _ = x := by
      apply omegaHaarCompletion_pair_ext p
      intro g
      unfold V
      rw [ff_joint_swap_selfAdjoint]
      exact ff_joint_swap_pair p _ _ _ (ff_buffer_bridge_norm p v b c d hc l)

theorem ff_buffer_admit (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l : TreeN) : U p v b c d l (u p v b d o) = u p v b c o := by
  have h := ff_buffer_back_of_forward p _ _ _
    (ff_buffer_pair_cycle p v b _ l (ff_buffer_arm_gram p v b d))
    (ff_buffer_c_top p v b d l)
  change E p (ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l))
     (E p (C p v b (ffBufferWord b c) l) (E p (r181ResponseStar (C p v b (ffBufferWord b d) l)) (u p v b d o))) = _
  rw [h,ff_buffer_forward_pass p v b c d hc,ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)]
  exact ff_buffer_swap_to_out p v b c d hc l

theorem ff_buffer_outgoing (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l k : TreeN) (hk : TreeN.PathLT k l) :
    U p v b c d l (u p v b c k) = u p v b c (s k) := by
  change E p (ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l))
     (E p (C p v b (ffBufferWord b c) l) (E p (r181ResponseStar (C p v b (ffBufferWord b d) l)) (u p v b c k))) = _
  rw [ff_buffer_backward_pass p v b d c (Ne.symm hc),ff_buffer_c_advance p v b c l k hk,
    ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)]
  exact ff_joint_swap_pass p _ _ _
    ((ff_buffer_arm_gram p v b c).2 o (s k) (fun h => nomatch h))
    (ff_buffer_arms_orthogonal p v b d c (Ne.symm hc) l _)

theorem ff_buffer_incoming (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l k : TreeN) (hk : TreeN.PathLT k l) :
    U p v b c d l (u p v b d (s k)) = u p v b d k := by
  have h := ff_buffer_back_of_forward p _ _ _
    (ff_buffer_pair_cycle p v b _ l (ff_buffer_arm_gram p v b d))
    (ff_buffer_c_advance p v b d l k hk)
  change E p (ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l))
     (E p (C p v b (ffBufferWord b c) l) (E p (r181ResponseStar (C p v b (ffBufferWord b d) l)) (u p v b d (s k)))) = _
  rw [h,ff_buffer_forward_pass p v b c d hc,ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)]
  exact ff_joint_swap_pass p _ _ _
    (ff_buffer_arms_orthogonal p v b c d hc o _)
    ((ff_buffer_arm_gram p v b d).2 l k (Ne.symm (TreeN.ne_of_lt hk)))

theorem ff_buffer_wrap (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l : TreeN) :
    U p v b c d l (u p v b c l) = u p v b d l := by
  change E p (ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l))
     (E p (C p v b (ffBufferWord b c) l) (E p (r181ResponseStar (C p v b (ffBufferWord b d) l)) (u p v b c l))) = _
  rw [ff_buffer_backward_pass p v b d c (Ne.symm hc),ff_buffer_c_top,
    ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)]
  exact ff_joint_swap_left p _ _ ((ff_buffer_arm_gram p v b c).1 o)
    (ff_buffer_arms_orthogonal p v b d c (Ne.symm hc) l o)


private theorem ff_buffer_swap_selfadj (p v : N) (b : TreeN) (i j : P3jrIndex b) (x : H p)
    (hu : B p (M p v b i) (M p v b i) = 𝟙) :
    E p (r181ResponseStar (ffBufferSwap p v b i j)) x = E p (ffBufferSwap p v b i j) x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [← r181ResponseStar_pair,ff_buffer_eval_swap p v b i j y hu,
    ff_buffer_eval_swap p v b i j x hu,ff_joint_swap_selfAdjoint]

private theorem ff_buffer_swap_involution (p v : N) (b : TreeN) (i j : P3jrIndex b) (x : H p)
    (hu : B p (M p v b i) (M p v b i) = 𝟙)
    (hd : B p (D p (M p v b i) (M p v b j)) (D p (M p v b i) (M p v b j)) = 𝟙+𝟙) :
    E p (ffBufferSwap p v b i j) (E p (ffBufferSwap p v b i j) x) = x := by
  rw [ff_buffer_eval_swap p v b i j _ hu,ff_buffer_eval_swap p v b i j x hu]
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [ff_joint_swap_selfAdjoint]
  exact ff_joint_swap_pair p _ _ _ hd

private theorem ff_buffer_cycle_right_inverse (p v : N) (b : TreeN) (a : TreeN → P3jrIndex b)
    (l : TreeN) (hg : ffCycleGram p (fun n => M p v b (a n))) (x : H p) :
    E p (C p v b a l) (E p (r181ResponseStar (C p v b a l)) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    cases c
    let V := ffBufferSwap p v b (a o) (a (s l))
    change E p V (E p (C p v b a l) (E p (r181ResponseStar (C p v b a l))
      (E p (r181ResponseStar V) x))) = x
    rw [ih,ff_buffer_swap_selfadj p v b _ _ _ (hg.1 o)]
    apply ff_buffer_swap_involution p v b _ _ _ (hg.1 o)
    have h : o ≠ s l := fun h => nomatch h
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,hg.1 o,hg.1 (s l),hg.2 o (s l) h,
      hg.2 (s l) o (Ne.symm h),neg_zero,add_zero,zero_add,neg_neg]

theorem ff_buffer_step_pair_preserved (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l : TreeN) (x y : H p) :
    B p (U p v b c d l x) (U p v b c d l y) = B p x y := by
  let V := ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l)
  let T := C p v b (ffBufferWord b c) l
  let R := C p v b (ffBufferWord b d) l
  let x' := E p T (E p (r181ResponseStar R) x)
  let y' := E p T (E p (r181ResponseStar R) y)
  change B p (E p V x') (E p V y') = _
  rw [ff_buffer_eval_swap p v b _ _ _ ( (ff_buffer_arm_gram p v b c).1 o),
    ff_buffer_eval_swap p v b _ _ _ ( (ff_buffer_arm_gram p v b c).1 o),
    ff_joint_swap_pair p _ _ _ (ff_buffer_bridge_norm p v b c d hc l)]
  change B p (E p T (E p (r181ResponseStar R) x)) (E p T (E p (r181ResponseStar R) y)) = _
  rw [ff_buffer_pair_cycle p v b _ l (ff_buffer_arm_gram p v b c),
    ← r181ResponseStar_pair p R,ff_buffer_cycle_right_inverse p v b _ l (ff_buffer_arm_gram p v b d)]

theorem ff_buffer_back_on_arms (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (hc : c ≠ d)
    (l k : TreeN) (hk : TreeN.PathLT k l) :
    let V := E p (r181ResponseStar (ffBufferStep p v b c d l))
    V (u p v b c (s k)) = u p v b c k ∧ V (u p v b c o) = u p v b d o ∧
    V (u p v b d k) = u p v b d (s k) := by
  let h := ff_buffer_step_pair_preserved p v b c d hc l
  exact ⟨ff_buffer_back_of_forward p _ _ _ h (ff_buffer_outgoing p v b c d hc l k hk),
    ff_buffer_back_of_forward p _ _ _ h (ff_buffer_admit p v b c d hc l),
    ff_buffer_back_of_forward p _ _ _ h (ff_buffer_incoming p v b c d hc l k hk)⟩

def ffBufferRead (v : N) (b : TreeN) (c : Child (r248Arity b)) : OmegaHaarAnchorIndex :=
  r249Deep v b b [c]

theorem ff_buffer_read_same (p v : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) :
    P p (ffBufferRead v b c) (u p v b c k) = u p v b c k := by
  unfold ffBufferMode p3jbBlock ffBufferRead ffBufferWord
  rw [← omegaHaarCompletion_reminimize_rebase]
  exact congrArg (omegaHaarCompletion_rebase v p)
    (r249_block_below_fixed v b b (TreeN.le_refl _) [c] (w b k) _ (r249_amp_balanced _ _))

theorem ff_buffer_read_cross (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c.idx ≠ d.idx) (k : TreeN) :
    P p (ffBufferRead v b c) (u p v b d k) = Z p := by
  let x := u p v b d k
  have hh := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x
    (cnna111_sibling_anchors_disjoint v b c.idx d.idx hc)
  change P p (ffBufferRead v b c) (P p (ffBufferRead v b d) x) = Z p at hh
  rw [ff_buffer_read_same p v b d k] at hh
  exact hh

theorem ff_buffer_out_after_entry (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l k : TreeN) (hk : TreeN.PathLE k l) :
    I p (U p v b c d l) (s k) (u p v b d o) = u p v b c k := by
  induction k with
  | nil => exact ff_buffer_admit p v b c d hc l
  | cons a k ih =>
    cases a
    change TreeN.PathLE (s k) l at hk
    have hl := TreeN.lt_of_succ_le hk
    change U p v b c d l (I p (U p v b c d l) (s k) (u p v b d o)) = u p v b c (s k)
    rw [ih (TreeN.le_of_lt hl),ff_buffer_outgoing p v b c d hc l k hl]

theorem ff_buffer_at_fixed_read (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c.idx ≠ d.idx) (l k : TreeN) (hk : TreeN.PathLE k l) :
    let q := ffBufferRead v b c
    let x := u p v b d o
    let y := I p (U p v b c d l) (s k) x
    P p q x = Z p ∧ P p q y = y ∧ B p y y = 𝟙 := by
  dsimp only
  have hn : c ≠ d := fun h => hc (congrArg Child.idx h)
  rw [ff_buffer_out_after_entry p v b c d hn l k hk]
  exact ⟨ff_buffer_read_cross p v b c d hc o,ff_buffer_read_same p v b c k,
    (ff_buffer_arm_gram p v b c).1 k⟩

theorem ff_buffer_step_inverse (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l : TreeN) (x : H p) :
    let V := ffBufferStep p v b c d l
    E p (r181ResponseStar V) (E p V x) = x ∧ E p V (E p (r181ResponseStar V) x) = x := by
  let V := ffBufferStep p v b c d l
  let J := ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l)
  let T := C p v b (ffBufferWord b c) l
  let R := C p v b (ffBufferWord b d) l
  constructor
  · exact ff_buffer_back_of_forward p V _ _ (ff_buffer_step_pair_preserved p v b c d hc l) rfl
  · rw [show r181ResponseStar V = .product (.product R (r181ResponseStar T)) (r181ResponseStar J) by
      change R181ResponseExpr.product (.product (r181ResponseStar (r181ResponseStar R)) (r181ResponseStar T))
        (r181ResponseStar J) = _
      rw [r181ResponseStar_involutive]]
    change E p J (E p T (E p (r181ResponseStar R) (E p R (E p (r181ResponseStar T)
      (E p (r181ResponseStar J) x))))) = x
    have hg (y : H p) : E p (r181ResponseStar R) (E p R y) = y :=
      ff_buffer_back_of_forward p R _ _ (ff_buffer_pair_cycle p v b _ l (ff_buffer_arm_gram p v b d)) rfl
    rw [hg,ff_buffer_cycle_right_inverse p v b _ l (ff_buffer_arm_gram p v b c),
      ff_buffer_swap_selfadj p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)]
    exact ff_buffer_swap_involution p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)
      (ff_buffer_bridge_norm p v b c d hc l)

theorem ff_buffer_delay_countdown (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l k j : TreeN) (hk : TreeN.PathLE (k+j) l) :
    I p (U p v b c d l) k (u p v b d (k+j)) = u p v b d j := by
  induction k generalizing j with
  | nil => rfl
  | cons a k ih =>
    cases a
    change TreeN.PathLE (s (k+j)) l at hk
    have he : k+s j = s (k+j) := TreeN.add_succ k j
    have hh : TreeN.PathLE (k+s j) l := he ▸ hk
    have hl := TreeN.lt_of_succ_le hk
    have hj : TreeN.PathLT j l := TreeN.lt_of_le_of_lt (by
      rw [TreeN.add_comm k j]
      exact TreeN.le_add j k) hl
    change U p v b c d l (I p (U p v b c d l) k (u p v b d (s (k+j)))) = u p v b d j
    rw [← he,ih (s j) hh,ff_buffer_incoming p v b c d hc l j hj]

theorem ff_buffer_two_sided_stable (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l m k : TreeN) (hl : TreeN.PathLT k l) (hm : TreeN.PathLT k m) :
    let V := E p (r181ResponseStar (ffBufferStep p v b c d l))
    let W := E p (r181ResponseStar (ffBufferStep p v b c d m))
    U p v b c d l (u p v b c k) = U p v b c d m (u p v b c k) ∧
    U p v b c d l (u p v b d (s k)) = U p v b c d m (u p v b d (s k)) ∧
    V (u p v b c (s k)) = W (u p v b c (s k)) ∧
    V (u p v b d k) = W (u p v b d k) := by
  have a := ff_buffer_back_on_arms p v b c d hc l k hl
  have h := ff_buffer_back_on_arms p v b c d hc m k hm
  exact ⟨(ff_buffer_outgoing p v b c d hc l k hl).trans (ff_buffer_outgoing p v b c d hc m k hm).symm,
    (ff_buffer_incoming p v b c d hc l k hl).trans (ff_buffer_incoming p v b c d hc m k hm).symm,
    a.1.trans h.1.symm,a.2.2.trans h.2.2.symm⟩

theorem ff_buffer_windows_separated (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (l m : TreeN) (hl : TreeN.PathLT l m) :
    let x := u p v b c l
    let y := D p (U p v b c d l x) (U p v b c d m x)
    B p x x = 𝟙 ∧ B p y y = 𝟙+𝟙 := by
  dsimp only
  have h₁ := ff_buffer_wrap p v b c d hc l
  have h₂ := ff_buffer_outgoing p v b c d hc m l hl
  dsimp only at h₁ h₂
  rw [h₁,h₂]
  constructor
  · exact (ff_buffer_arm_gram p v b c).1 l
  · rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,(ff_buffer_arm_gram p v b d).1 l,
      (ff_buffer_arm_gram p v b c).1 (s l),ff_buffer_arms_orthogonal p v b d c (Ne.symm hc),
      ff_buffer_arms_orthogonal p v b c d hc,neg_zero,add_zero,zero_add,neg_neg]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_buffer_eval_swap
#print axioms LocalStar.Rootless.ff_buffer_eval_cycle
#print axioms LocalStar.Rootless.ff_buffer_arm_gram
#print axioms LocalStar.Rootless.ff_buffer_arms_orthogonal
#print axioms LocalStar.Rootless.ff_buffer_admit
#print axioms LocalStar.Rootless.ff_buffer_outgoing
#print axioms LocalStar.Rootless.ff_buffer_incoming
#print axioms LocalStar.Rootless.ff_buffer_wrap
#print axioms LocalStar.Rootless.ff_buffer_step_pair_preserved
#print axioms LocalStar.Rootless.ff_buffer_back_on_arms
#print axioms LocalStar.Rootless.ff_buffer_read_same
#print axioms LocalStar.Rootless.ff_buffer_read_cross
#print axioms LocalStar.Rootless.ff_buffer_out_after_entry
#print axioms LocalStar.Rootless.ff_buffer_at_fixed_read
#print axioms LocalStar.Rootless.ff_buffer_step_inverse
#print axioms LocalStar.Rootless.ff_buffer_delay_countdown
#print axioms LocalStar.Rootless.ff_buffer_two_sided_stable
#print axioms LocalStar.Rootless.ff_buffer_windows_separated
