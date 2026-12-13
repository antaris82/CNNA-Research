import Phase3_0172.GenesisLateralTailModulus

open CSR CRing TreeR TOField ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "E" => r181ResponseEval
local notation "q" => r248Arity
local notation "w" => p3jdSpineWord
local notation "u" => (fun p v b c j => ffBufferMode p v b (ffBufferWord b c j))
local notation "W" => ffBufferStep

private theorem ff_window_words_add (b k t : TreeN) :
    w b (k+t) = appL (w b k) (w b t) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change (Child.first (TreeN.zero_lt_succ (s b))) :: w b (k+t) =
      (Child.first (TreeN.zero_lt_succ (s b))) :: appL (w b k) (w b t)
    rw [ih]

theorem ff_window_front_contains (p v : N) (b : TreeN) (c : Child (q b)) (k j : TreeN)
    (hj : TreeN.PathLE k j) : P p (ffTailArm v b c k) (u p v b c j) = u p v b c j := by
  obtain ⟨t,ht⟩ := TreeN.exists_of_le hj
  have h : (ffBufferWord b c j).tail = appL (w b t) (ffBufferWord b c k).tail := by
    change appL (w b j) [c] = appL (w b t) (appL (w b k) [c])
    rw [ht,TreeN.add_comm k t,ff_window_words_add,appL_assoc]
  unfold ffBufferMode p3jbBlock ffTailArm
  rw [← omegaHaarCompletion_reminimize_rebase]
  change omegaHaarCompletion_rebase v p (P v (r249Deep v b b (ffBufferWord b c k).tail)
    (r249Eval v b (ffBufferWord b c j).tail (ffBufferWord b c j).head)) =
    omegaHaarCompletion_rebase v p (r249Eval v b (ffBufferWord b c j).tail (ffBufferWord b c j).head)
  rw [h]
  exact congrArg (omegaHaarCompletion_rebase v p)
    (r249_block_below_fixed v b b (TreeN.le_refl _) (ffBufferWord b c k).tail (w b t) _ (r249_amp_balanced _ _))

private theorem ff_window_cycle_fixed (p v : N) (b : TreeN) (c : Child (q b))
    (l : TreeN) (x : H p) (h : ∀ j, TreeN.PathLE j l → B p (u p v b c j) x = 𝟘) :
    E p (ffBufferCycle p v b (ffBufferWord b c) l) x = x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a
    change E p (ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b c (s l)))
      (E p (ffBufferCycle p v b (ffBufferWord b c) l) x) = x
    rw [ih (fun j hj => h j (TreeN.le_trans hj (TreeN.le_of_lt (TreeN.lt_succ_self l)))),
      ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)]
    exact ff_joint_swap_pass p _ _ _ (h o (TreeN.PathLE.zero_le _)) (h (s l) (TreeN.le_refl _))

theorem ff_window_fixed_off_bank (p v : N) (b : TreeN) (c d : Child (q b)) (hcd : c ≠ d)
    (l : TreeN) (x : H p) (h : ∀ j, TreeN.PathLE j l →
      B p (u p v b c j) x = 𝟘 ∧ B p (u p v b d j) x = 𝟘) :
    E p (W p v b c d l) x = x ∧ E p (r181ResponseStar (W p v b c d l)) x = x := by
  let T := ffBufferCycle p v b (ffBufferWord b d) l
  have hf : E p T x = x := ff_window_cycle_fixed p v b d l x (fun j hj => (h j hj).2)
  have he : ∀ y z, B p (E p T y) (E p T z) = B p y z := by
    intro y z
    rw [ff_buffer_eval_cycle p v b _ _ _ (ff_buffer_arm_gram p v b d),
      ff_buffer_eval_cycle p v b _ _ _ (ff_buffer_arm_gram p v b d)]
    exact ff_cycle_pair_preserved p _ (ff_buffer_arm_gram p v b d) _ _ _
  have hb : E p (r181ResponseStar T) x = x := by
    apply omegaHaarCompletion_pair_ext p
    intro k
    rw [← r181ResponseStar_pair]
    calc
      B p (E p T k) x = B p (E p T k) (E p T x) := congrArg (B p (E p T k)) hf.symm
      _ = B p k x := he k x
  have hu : E p (W p v b c d l) x = x := by
    change E p (ffBufferSwap p v b (ffBufferWord b c o) (ffBufferWord b d l))
      (E p (ffBufferCycle p v b (ffBufferWord b c) l) (E p (r181ResponseStar T) x)) = x
    rw [hb,ff_window_cycle_fixed p v b c l x (fun j hj => (h j hj).1),
      ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 o)]
    exact ff_joint_swap_pass p _ _ _ (h o (TreeN.PathLE.zero_le _)).1 (h l (TreeN.le_refl _)).2
  have hh := (ff_buffer_step_inverse p v b c d hcd l x).1
  change E p (r181ResponseStar (W p v b c d l)) (E p (W p v b c d l) x) = x at hh
  rw [hu] at hh
  exact ⟨hu,hh⟩

private theorem ff_window_strip_decompose (p : N) (a x : H p) :
    x = A p (D p x a) a := by
  apply omegaHaarCompletion_pair_ext p
  intro v
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    add_assoc,neg_add_cancel,add_zero]

private theorem ff_window_strip_agree (p : N) (T R : R181ResponseExpr) (x a : H p)
    (h : B p a x = 𝟘 ∨ E p T a = E p R a)
    (he : E p T (D p x (S p (B p a x) a)) = E p R (D p x (S p (B p a x) a))) :
    E p T x = E p R x := by
  have hh : E p T (S p (B p a x) a) = E p R (S p (B p a x) a) := by
    rw [r181ResponseEval_scale,r181ResponseEval_scale]
    rcases h with h | h
    · rw [h,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero]
    · rw [h]
  exact ((congrArg (E p T) (ff_window_strip_decompose p (S p (B p a x) a) x))).trans
    ((r181ResponseEval_add p T _ _).trans
      ((show A p _ _ = A p _ _ by rw [he,hh]).trans
        ((r181ResponseEval_add p R _ _).symm.trans
          (congrArg (E p R) (ff_window_strip_decompose p (S p (B p a x) a) x).symm))))

private theorem ff_window_strip_pair_self (p : N) (a x : H p) (h : B p a a = 𝟙) :
    B p a (D p x (S p (B p a x) a)) = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,h,mul_one,add_neg_cancel]

private theorem ff_window_strip_pair_orthogonal (p : N) (a b x : H p) (h : B p b a = 𝟘) :
    B p b (D p x (S p (B p a x) a)) = B p b x := by
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,h,mul_zero,neg_zero,add_zero]

private theorem ff_window_bank_ext (p : N) (a b : TreeN → H p)
    (ha : ffCycleGram p a) (hb : ffCycleGram p b)
    (hab : ∀ i j, B p (a i) (b j) = 𝟘) (hba : ∀ i j, B p (b i) (a j) = 𝟘)
    (T R : R181ResponseExpr)
    (fixed : ∀ y, (∀ j, B p (a j) y = 𝟘 ∧ B p (b j) y = 𝟘) → E p T y = E p R y)
    (n : TreeN) (x : H p)
    (hz : ∀ j, TreeN.PathLE n j → B p (a j) x = 𝟘 ∧ B p (b j) x = 𝟘)
    (hc : ∀ j, TreeN.PathLT j n →
      (B p (a j) x = 𝟘 ∨ E p T (a j) = E p R (a j)) ∧
      (B p (b j) x = 𝟘 ∨ E p T (b j) = E p R (b j))) : E p T x = E p R x := by
  induction n generalizing x with
  | nil => exact fixed x (fun j => hz j (TreeN.PathLE.zero_le _))
  | cons k n ih =>
    cases k
    let x₁ := D p x (S p (B p (a n) x) (a n))
    let x₂ := D p x₁ (S p (B p (b n) x₁) (b n))
    have ha₂ (j : TreeN) (hn : j ≠ n) : B p (a j) x₂ = B p (a j) x := by
      exact (ff_window_strip_pair_orthogonal p _ _ _ (hab _ _)).trans
        (ff_window_strip_pair_orthogonal p _ _ _ (ha.2 _ _ hn))
    have hb₂ (j : TreeN) (hn : j ≠ n) : B p (b j) x₂ = B p (b j) x := by
      exact (ff_window_strip_pair_orthogonal p _ _ _ (hb.2 _ _ hn)).trans
        (ff_window_strip_pair_orthogonal p _ _ _ (hba _ _))
    apply ff_window_strip_agree p T R x (a n) (hc n (TreeN.lt_succ_self _)).1
    apply ff_window_strip_agree p T R x₁ (b n)
    · rw [show B p (b n) x₁ = B p (b n) x from ff_window_strip_pair_orthogonal p _ _ _ (hba _ _)]
      exact (hc n (TreeN.lt_succ_self _)).2
    · apply ih x₂
      · intro j hj
        rcases TreeN.eq_or_lt_of_le hj with hj | hj
        · subst j
          exact ⟨(ff_window_strip_pair_orthogonal p _ _ _ (hab _ _)).trans
            (ff_window_strip_pair_self p _ _ (ha.1 n)),ff_window_strip_pair_self p _ _ (hb.1 n)⟩
        · have hn := Ne.symm (TreeN.ne_of_lt hj)
          rw [ha₂ j hn,hb₂ j hn]
          exact hz j (TreeN.succ_le_of_lt hj)
      · intro j hj
        have hn := TreeN.ne_of_lt hj
        rw [ha₂ j hn,hb₂ j hn]
        exact hc j (TreeN.lt_trans hj (TreeN.lt_succ_self n))

theorem ff_window_agree_away_from_deep_bank (p v : N) (b : TreeN) (c d : Child (q b)) (hcd : c ≠ d)
    (l m : TreeN) (hlm : TreeN.PathLE l m) (x : H p)
    (hz : ∀ j, TreeN.PathLE l j → B p (u p v b c j) x = 𝟘 ∧ B p (u p v b d j) x = 𝟘) :
    E p (W p v b c d l) x = E p (W p v b c d m) x ∧
    E p (r181ResponseStar (W p v b c d l)) x = E p (r181ResponseStar (W p v b c d m)) x := by
  let T := W p v b c d l
  let R := W p v b c d m
  have fx (y : H p) (h : ∀ j, B p (u p v b c j) y = 𝟘 ∧ B p (u p v b d j) y = 𝟘) :
      E p T y = E p R y ∧ E p (r181ResponseStar T) y = E p (r181ResponseStar R) y := by
    have h₁ := ff_window_fixed_off_bank p v b c d hcd l y (fun j _ => h j)
    have h₂ := ff_window_fixed_off_bank p v b c d hcd m y (fun j _ => h j)
    exact ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  have bank := ff_window_bank_ext p (u p v b c) (u p v b d)
    (ff_buffer_arm_gram p v b c) (ff_buffer_arm_gram p v b d)
    (ff_buffer_arms_orthogonal p v b c d hcd) (ff_buffer_arms_orthogonal p v b d c (Ne.symm hcd))
  constructor
  · apply bank T R (fun y h => (fx y h).1) l x hz
    intro j hj
    have hm := TreeN.lt_of_lt_of_le hj hlm
    refine ⟨Or.inr (ff_buffer_two_sided_stable p v b c d hcd l m j hj hm).1,Or.inr ?_⟩
    cases j with
    | nil => exact (ff_buffer_admit p v b c d hcd l).trans (ff_buffer_admit p v b c d hcd m).symm
    | cons a j =>
      cases a
      have hj' := TreeN.lt_trans (TreeN.lt_succ_self j) hj
      exact (ff_buffer_two_sided_stable p v b c d hcd l m j hj' (TreeN.lt_of_lt_of_le hj' hlm)).2.1
  · apply bank (r181ResponseStar T) (r181ResponseStar R) (fun y h => (fx y h).2) l x hz
    intro j hj
    have hm := TreeN.lt_of_lt_of_le hj hlm
    refine ⟨Or.inr ?_,Or.inr (ff_buffer_two_sided_stable p v b c d hcd l m j hj hm).2.2.2⟩
    cases j with
    | nil =>
      exact (ff_buffer_back_on_arms p v b c d hcd l o hj).2.1.trans
        (ff_buffer_back_on_arms p v b c d hcd m o hm).2.1.symm
    | cons a j =>
      cases a
      have hj' := TreeN.lt_trans (TreeN.lt_succ_self j) hj
      exact (ff_buffer_two_sided_stable p v b c d hcd l m j hj' (TreeN.lt_of_lt_of_le hj' hlm)).2.2.1

def ffWindowTail (p v : N) (b : TreeN) (c d : Child (q b)) (l : TreeN) (x : H p) : H p :=
  p3dsLayerSum p [ffTailArm v b c l,ffTailArm v b d l] x

private theorem ff_window_tail_fixed (p v : N) (b : TreeN) (c d : Child (q b)) (hcd : c.idx ≠ d.idx)
    (l j : TreeN) (hj : TreeN.PathLE l j) :
    ffWindowTail p v b c d l (u p v b c j) = u p v b c j ∧
    ffWindowTail p v b c d l (u p v b d j) = u p v b d j := by
  let a := ffTailArm v b c l
  let e := ffTailArm v b d l
  have ha := ff_window_front_contains p v b c l j hj
  have he := ff_window_front_contains p v b d l j hj
  have h₁ := omegaHaarCompletion_reminimize_disjoint_zero p e a (u p v b c j)
    (ff_tail_arms_disjoint v b b d c (Ne.symm hcd) l l)
  have h₂ := omegaHaarCompletion_reminimize_disjoint_zero p a e (u p v b d j)
    (ff_tail_arms_disjoint v b b c d hcd l l)
  change P p e (P p a (u p v b c j)) = Z p at h₁
  change P p a (P p e (u p v b d j)) = Z p at h₂
  rw [ha] at h₁
  rw [he] at h₂
  constructor
  · change A p (P p a (u p v b c j)) (A p (P p e (u p v b c j)) (Z p)) = _
    rw [omegaHaarCompletion_add_zero,ha,h₁,omegaHaarCompletion_add_zero]
  · change A p (P p a (u p v b d j)) (A p (P p e (u p v b d j)) (Z p)) = _
    rw [omegaHaarCompletion_add_zero,he,h₂]
    exact (omegaHaarCompletion_add_comm p _ _).trans (omegaHaarCompletion_add_zero p _)

theorem ff_window_agree_off_tail (p v : N) (b : TreeN) (c d : Child (q b)) (hcd : c.idx ≠ d.idx)
    (l m : TreeN) (hlm : TreeN.PathLE l m) (x : H p) :
    let y := D p x (ffWindowTail p v b c d l x)
    E p (W p v b c d l) y = E p (W p v b c d m) y ∧
    E p (r181ResponseStar (W p v b c d l)) y = E p (r181ResponseStar (W p v b c d m)) y := by
  let ncd : c ≠ d := fun h => hcd (congrArg Child.idx h)
  apply ff_window_agree_away_from_deep_bank p v b c d ncd l m hlm
  intro j hj
  have h := ff_window_tail_fixed p v b c d hcd l j hj
  let F := [ffTailArm v b c l,ffTailArm v b d l]
  constructor
  · change B p (u p v b c j) (D p x (p3dsLayerSum p F x)) = 𝟘
    rw [omegaHaarCompletion_pair_difference_right,← p3ds_layer_selfAdjoint p F]
    change B p (u p v b c j) x + -B p (ffWindowTail p v b c d l (u p v b c j)) x = 𝟘
    rw [h.1,add_neg_cancel]
  · change B p (u p v b d j) (D p x (p3dsLayerSum p F x)) = 𝟘
    rw [omegaHaarCompletion_pair_difference_right,← p3ds_layer_selfAdjoint p F]
    change B p (u p v b d j) x + -B p (ffWindowTail p v b c d l (u p v b d j)) x = 𝟘
    rw [h.2,add_neg_cancel]

local notation "En" => omegaHaarCompletion_energy
local notation "Sq" => r73HaarSqDist

private theorem ff_window_sqdist_shared (p : N) (a x y : H p) :
    Sq p (A p a x) (A p a y) = Sq p x y := by
  unfold r73HaarSqDist
  apply congrArg (En p)
  apply omegaHaarCompletion_pair_ext p
  intro k
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    neg_add,add_assoc,add_left_comm (B p k x),← add_assoc,add_neg_cancel,zero_add]

private theorem ff_window_sqdist_bound (p : N) (x y : H p) :
    Sq p x y ≤ omegaRealTwo * En p x + omegaRealTwo * En p y := by
  have hh := p3h_sqdist_add_bound p x (Z p) (Z p) y
  rw [omegaHaarCompletion_add_zero,omegaHaarCompletion_add_comm p (Z p) y,
    omegaHaarCompletion_add_zero,p3g_sqdist_symm p (Z p) y] at hh
  unfold r73HaarSqDist at hh
  rw [p3gp_difference_zero_right,p3gp_difference_zero_right] at hh
  exact hh

private theorem ff_window_sqdist_via_tail (p : N) (T R : R181ResponseExpr) (x y : H p)
    (h : E p T (D p x y) = E p R (D p x y))
    (hT : En p (E p T y) = En p y) (hR : En p (E p R y) = En p y) :
    Sq p (E p T x) (E p R x) ≤ omegaRealTwo * En p y + omegaRealTwo * En p y := by
  have he := ff_window_strip_decompose p y x
  have h₁ := (congrArg (E p T) he).trans (r181ResponseEval_add p T _ _)
  have h₂ := (congrArg (E p R) he).trans (r181ResponseEval_add p R _ _)
  rw [h₁,h₂,h,ff_window_sqdist_shared]
  have hb := ff_window_sqdist_bound p (E p T y) (E p R y)
  rw [hT,hR] at hb
  exact hb

theorem ff_window_step_energy (p v : N) (b : TreeN) (c d : Child (q b)) (hn : c ≠ d)
    (l : TreeN) (x : H p) :
    En p (E p (W p v b c d l) x) = En p x ∧
    En p (E p (r181ResponseStar (W p v b c d l)) x) = En p x := by
  constructor
  · rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
      ff_buffer_step_pair_preserved p v b c d hn l]
  · let T := W p v b c d l
    let y := E p (r181ResponseStar T) x
    have hh := (ff_buffer_step_inverse p v b c d hn l x).2
    change E p T y = x at hh
    have hep := ff_buffer_step_pair_preserved p v b c d hn l y y
    change B p (E p T y) (E p T y) = B p y y at hep
    rw [hh,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hep
    exact hep.symm

theorem ff_window_squared_error (p v : N) (b : TreeN) (c d : Child (q b)) (hcd : c.idx ≠ d.idx)
    (l m : TreeN) (hlm : TreeN.PathLE l m) (x : H p) :
    let T := W p v b c d l
    let R := W p v b c d m
    let e := En p (ffWindowTail p v b c d l x)
    Sq p (E p T x) (E p R x) ≤ omegaRealTwo * e + omegaRealTwo * e ∧
    Sq p (E p (r181ResponseStar T) x) (E p (r181ResponseStar R) x) ≤ omegaRealTwo * e + omegaRealTwo * e := by
  let hn : c ≠ d := fun h => hcd (congrArg Child.idx h)
  let y := ffWindowTail p v b c d l x
  have h := ff_window_agree_off_tail p v b c d hcd l m hlm x
  have ht := ff_window_step_energy p v b c d hn l y
  have hr := ff_window_step_energy p v b c d hn m y
  exact ⟨ff_window_sqdist_via_tail p _ _ x y h.1 ht.1 hr.1,ff_window_sqdist_via_tail p _ _ x y h.2 ht.2 hr.2⟩

private theorem ff_window_precision (k : TreeN) (e : TreeR QStar)
    (he : e ≤ TreeR.ofQ (eps (K := QStar) (s (s k)))) :
    omegaRealTwo * e + omegaRealTwo * e ≤ TreeR.ofQ (eps (K := QStar) k) := by
  have h := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg he
  have h₁ := TreeR.add_le_add h h
  rw [omegaRealTwo_mul_eq_add (TreeR.ofQ (eps (K := QStar) (s (s k)))),← TreeR.ofQ_add,eps_succ_add,← TreeR.ofQ_add,eps_succ_add] at h₁
  exact h₁

theorem ff_window_named_cauchy_both (p : N) (x : OmegaHaarNamedEnergyCauchy p)
    (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN)
    (b : TreeN) (c d : Child (q b)) (hcd : c.idx ≠ d.idx) (k l m : TreeN)
    (hl : TreeN.PathLE (ffTailNamedModulus p x (s (s k))) l)
    (hm : TreeN.PathLE (ffTailNamedModulus p x (s (s k))) m) :
    let v := OmegaNode.side z h hn a
    let y := omegaHaarNamedEnergy_class p x
    let T := W p v b c d l
    let R := W p v b c d m
    Sq p (E p T y) (E p R y) ≤ TreeR.ofQ (eps (K := QStar) k) ∧
    Sq p (E p (r181ResponseStar T) y) (E p (r181ResponseStar R) y) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let v := OmegaNode.side z h hn a
  let y := omegaHaarNamedEnergy_class p x
  dsimp only
  have key (i j : TreeN) (hi : TreeN.PathLE (ffTailNamedModulus p x (s (s k))) i)
      (hij : TreeN.PathLE i j) :
      let T := W p v b c d i
      let R := W p v b c d j
      Sq p (E p T y) (E p R y) ≤ TreeR.ofQ (eps (K := QStar) k) ∧
      Sq p (E p (r181ResponseStar T) y) (E p (r181ResponseStar R) y) ≤ TreeR.ofQ (eps (K := QStar) k) := by
    have hb := ff_window_squared_error p v b c d hcd i j hij y
    have h₁ := ff_tail_named_two_arms p x (s (s k)) z h hn a b b c d hcd i i hi hi
    have hp := ff_window_precision k (En p (ffWindowTail p v b c d i y)) h₁
    exact ⟨TreeR.le_trans hb.1 hp,TreeR.le_trans hb.2 hp⟩
  rcases TreeN.le_or_lt l m with hle | hlt
  · exact key l m hl hle
  · have hh := key m l hm (TreeN.le_of_lt hlt)
    constructor
    · rw [p3g_sqdist_symm]
      exact hh.1
    · rw [p3g_sqdist_symm]
      exact hh.2

theorem ff_window_cauchy_both (p : N) (x : H p) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (b : TreeN) (c d : Child (q b)) (hcd : c.idx ≠ d.idx) :
    let v := OmegaNode.side z h hn a
    ∃ μ : TreeN → TreeN, ∀ k l m, TreeN.PathLE (μ k) l → TreeN.PathLE (μ k) m →
      let T := W p v b c d l
      let R := W p v b c d m
      Sq p (E p T x) (E p R x) ≤ TreeR.ofQ (eps (K := QStar) k) ∧
      Sq p (E p (r181ResponseStar T) x) (E p (r181ResponseStar R) x) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  refine Quotient.inductionOn x ?_
  intro n
  exact ⟨fun k => ffTailNamedModulus p n (s (s k)),
    fun k l m hl hm => ff_window_named_cauchy_both p n z h hn a b c d hcd k l m hl hm⟩

#print axioms LocalStar.Rootless.ff_window_front_contains
#print axioms LocalStar.Rootless.ff_window_fixed_off_bank
#print axioms LocalStar.Rootless.ff_window_agree_away_from_deep_bank
#print axioms LocalStar.Rootless.ff_window_agree_off_tail
#print axioms LocalStar.Rootless.ff_window_step_energy
#print axioms LocalStar.Rootless.ff_window_squared_error
#print axioms LocalStar.Rootless.ff_window_named_cauchy_both
#print axioms LocalStar.Rootless.ff_window_cauchy_both

end LocalStar.Rootless
