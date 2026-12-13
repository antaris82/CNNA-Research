import Phase3_0172.GenesisBilateralBuffer
import Phase3_0120.BranchAccess
import Phase3_0123.ScheduleControls

open CSR CRing TreeR ListOps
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
local notation "E" => r181ResponseEval
local notation "C" => Child (r248Arity TreeN.zero)
local notation "w" => p3jdSpineWord
local notation "side" => OmegaNode.side
local notation "u" => (fun p v c k => ffBufferMode p v o (ffBufferWord o c k))

def ffSideDepth : N → TreeN
  | .spine _ => o
  | .side _ _ _ a => Word.depth a

def ffRayBound : R181ResponseExpr → TreeN
  | .unit => o
  | .sector a => ffSideDepth a.root
  | .sum T V => TreeN.maxN (ffRayBound T) (ffRayBound V)
  | .scale _ T => ffRayBound T
  | .product T V => TreeN.maxN (ffRayBound T) (ffRayBound V)

theorem ff_ray_bound (T : R181ResponseExpr) (k : TreeN) (hk : TreeN.PathLE (ffRayBound T) k) :
    r185RegionExpr (fun a => TreeN.PathLE (ffSideDepth a.root) k) T := by
  induction T with
  | unit => exact True.intro
  | sector _ => exact hk
  | sum T V ihT ihV =>
    exact ⟨ihT (TreeN.le_trans (TreeN.le_maxN_left _ _) hk),
      ihV (TreeN.le_trans (TreeN.le_maxN_right _ _) hk)⟩
  | scale _ _ ih => exact ih hk
  | product T V ihT ihV =>
    exact ⟨ihT (TreeN.le_trans (TreeN.le_maxN_left _ _) hk),
      ihV (TreeN.le_trans (TreeN.le_maxN_right _ _) hk)⟩

private theorem ff_ray_depth_embed (t : R248Word o) :
    Word.depth (ArityEmbedding.wordOmega t) = Word.depth t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    change s (Word.depth (ArityEmbedding.wordOmega t)) = s (Word.depth t)
    rw [ih]

private theorem ff_ray_depth_append {α : Type} (t a : List α) :
    Word.depth (t ++ a) = Word.depth t + Word.depth a := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    change s (Word.depth (t ++ a)) = s (Word.depth t + Word.depth a)
    rw [ih]

def ffRayFront (v : N) (c : C) (k : TreeN) : OmegaHaarAnchorIndex :=
  r249Deep v o o (ffBufferWord o c k).tail

private theorem ff_ray_word_depth (c : C) (k : TreeN) : Word.depth (ffBufferWord o c k).tail = s k := by
  change Word.depth (appL (w o k) [c]) = _
  rw [LocalStar.WordAlg.depth_appL,p3jd_word_depth]
  exact TreeN.add_one k

theorem ff_ray_cone_deeper (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN)
    (c : C) (k : TreeN) (r : N)
    (hr : OmegaInCone o (ffRayFront (side z h hn a) c k).root r) :
    TreeN.PathLT k (ffSideDepth r) := by
  obtain ⟨v,hv⟩ := hr
  let t := ArityEmbedding.wordOmega (ffBufferWord o c k).tail
  change omegaDescend o (omegaDescend o (side z h hn a) t) v = r at hv
  rw [p3sel_side_descend_base,p3sel_side_descend_base] at hv
  rw [← hv]
  change TreeN.PathLT k (Word.depth (v ++ (t ++ a)))
  rw [ff_ray_depth_append,ff_ray_depth_append,ff_ray_depth_embed,ff_ray_word_depth]
  apply TreeN.lt_of_lt_of_le (TreeN.lt_succ_self k)
  exact TreeN.le_trans (TreeN.le_add (s k) (Word.depth a)) (by
    rw [TreeN.add_comm (Word.depth v) (s k+Word.depth a)]
    exact TreeN.le_add _ _)

private theorem ff_ray_words_add (k t : TreeN) : w o (k+t) = appL (w o k) (w o t) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change (Child.first (TreeN.zero_lt_succ (s o))) :: w o (k+t) =
      (Child.first (TreeN.zero_lt_succ (s o))) :: appL (w o k) (w o t)
    rw [ih]

theorem ff_ray_front_contains_later (p v : N) (c : C) (k j : TreeN) (hj : TreeN.PathLE k j) :
    P p (ffRayFront v c k) (u p v c j) = u p v c j := by
  obtain ⟨t,ht⟩ := TreeN.exists_of_le hj
  have h : (ffBufferWord o c j).tail = appL (w o t) (ffBufferWord o c k).tail := by
    change appL (w o j) [c] = appL (w o t) (appL (w o k) [c])
    rw [ht,TreeN.add_comm k t,ff_ray_words_add,appL_assoc]
  unfold ffBufferMode p3jbBlock ffRayFront
  rw [← omegaHaarCompletion_reminimize_rebase]
  change omegaHaarCompletion_rebase v p (P v (r249Deep v o o (ffBufferWord o c k).tail)
    (r249Eval v o (ffBufferWord o c j).tail (ffBufferWord o c j).head)) =
    omegaHaarCompletion_rebase v p (r249Eval v o (ffBufferWord o c j).tail (ffBufferWord o c j).head)
  rw [h]
  exact congrArg (omegaHaarCompletion_rebase v p)
    (r249_block_below_fixed v o o (TreeN.le_refl _) (ffBufferWord o c k).tail (w o t) _ (r249_amp_balanced _ _))

theorem ff_ray_expr_eventual_scalar (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN)
    (c : C) (T : R181ResponseExpr) (k : TreeN) (hk : TreeN.PathLE (ffRayBound T) k) :
    ∃ r : TreeR QStar, ∀ j, TreeN.PathLE k j →
      E p T (u p (side z h hn a) c j) = S p r (u p (side z h hn a) c j) := by
  let v : N := side z h hn a
  let b := ffRayFront v c k
  have hl : r185RegionExpr (fun x => ¬ OmegaInCone o b.root x.root) T :=
    r185RegionExpr_mono _ _ (fun x hx hc =>
      TreeN.not_lt_of_le hx (ff_ray_cone_deeper z h hn a c k x.root hc)) T (ff_ray_bound T k hk)
  obtain ⟨r,hr⟩ := p3dr_outside_binary_expr p b rfl T hl
  exact ⟨r,fun j hj => hr _ (ff_ray_front_contains_later p v c k j hj)⟩


theorem ff_ray_unit_transfer_gap (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c d : C) (hc : c ≠ d) (T : R181ResponseExpr) :
    ∃ k : TreeN, ∀ j l : TreeN, TreeN.PathLE k j → TreeN.PathLT j l →
      let v : N := side z h hn a
      let x := u p v c j
      let y := u p v c (s j)
      B p x x = 𝟙 ∧ B p y y = 𝟙 ∧
        B p y (D p (E p (ffBufferStep p v o c d l) x) (E p T x)) = 𝟙 := by
  let k := ffRayBound T
  let v : N := side z h hn a
  obtain ⟨r,hr⟩ := ff_ray_expr_eventual_scalar p z h hn a c T k (TreeN.le_refl k)
  have hg := ff_buffer_arm_gram p v o c
  refine ⟨k,fun j l hj hl => ⟨hg.1 j,hg.1 (s j),?_⟩⟩
  have he : E p (ffBufferStep p v o c d l) (u p v c j) = u p v c (s j) :=
    ff_buffer_outgoing p v o c d hc l j hl
  change B p (u p v c (s j)) (D p (E p (ffBufferStep p v o c d l) (u p v c j))
    (E p T (u p v c j))) = 𝟙
  rw [he,hr j hj,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    hg.1 (s j),hg.2 (s j) j (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self j))),mul_zero,neg_zero,add_zero]

theorem ff_ray_squared_transfer_gap (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c d : C) (hc : c ≠ d) (T : R181ResponseExpr) :
    ∃ (k : TreeN) (r : TreeR QStar), ∀ j l : TreeN, TreeN.PathLE k j → TreeN.PathLT j l →
      let v : N := side z h hn a
      let x := u p v c j
      let e := D p (E p (ffBufferStep p v o c d l) x) (E p T x)
      B p e e = 𝟙+r*r := by
  let k := ffRayBound T
  let v : N := side z h hn a
  obtain ⟨r,hr⟩ := ff_ray_expr_eventual_scalar p z h hn a c T k (TreeN.le_refl k)
  have hg := ff_buffer_arm_gram p v o c
  refine ⟨k,r,fun j l hj hl => ?_⟩
  let x := u p v c j
  let y := u p v c (s j)
  let f := E p (ffBufferStep p v o c d l) x
  change B p (D p f (E p T x)) (D p f (E p T x)) = _
  have he : f = y := ff_buffer_outgoing p v o c d hc l j hl
  have hxy : B p x y = 𝟘 := hg.2 j (s j) (TreeN.ne_of_lt (TreeN.lt_succ_self j))
  have hyx : B p y x = 𝟘 := hg.2 (s j) j (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self j)))
  rw [he,hr j hj,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,hxy,hyx,hg.1 j,hg.1 (s j),
    mul_zero,neg_zero,add_zero,zero_add,mul_one,neg_neg]

local notation "U" => p3selTransport

private theorem ff_ray_transport_id (p : N) (x : H p) : U TreeZ.zeroZ p x = x := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  have hh (q : N) : omegaTranslate o TreeZ.zeroZ q = q := by
    cases q <;> simp only [omegaTranslate,show TreeZ.zeroZ = (𝟘 : TreeZ) from rfl,add_zero]
  rw [p3sel_transport_at,hh,hh,(omegaHaarNamedEnergyCompletion_pinned p x).gauge,neg_zero,add_zero]

private theorem ff_ray_front_side (z : TreeZ) (h : TreeN) (hn : h ≠ o) (a : Word TreeN)
    (c : C) (k : TreeN) :
    (ffRayFront (side z h hn a) c k).root =
      side z h hn (ArityEmbedding.wordOmega (ffBufferWord o c k).tail ++ a) := by
  change omegaDescend o (side z h hn a) (ArityEmbedding.wordOmega (ffBufferWord o c k).tail) = _
  rw [p3sel_side_descend_base]

theorem ff_ray_transported_off_diagonal (p : N) (z t : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c : C) (j : TreeN) :
    let v : N := side z h hn a
    B p (u p v c (s j)) (U t p (u p v c j)) = 𝟘 := by
  let v : N := side z h hn a
  let x := u p v c j
  let y := u p v c (s j)
  change B p y (U t p x) = _
  by_cases ht : t = TreeZ.zeroZ
  · rw [ht,ff_ray_transport_id]
    exact (ff_buffer_arm_gram p v o c).2 (s j) j (Ne.symm (TreeN.ne_of_lt (TreeN.lt_succ_self j)))
  · let r := ffRayFront v c (s j)
    let q := ffRayFront v c j
    let q' := r237TranslateAnchor (-t) q
    have hr : r.root = side z h hn _ := ff_ray_front_side z h hn a c (s j)
    have hq : q.root = side z h hn _ := ff_ray_front_side z h hn a c j
    have hq' : q'.root = side (z+ -t) h hn (ArityEmbedding.wordOmega (ffBufferWord o c j).tail ++ a) := by
      change omegaTranslate o (-t) q.root = _
      rw [hq]
      rfl
    have hz : z ≠ z+ -t := by
      intro he
      have hh : TreeZ.zeroZ = -t := CRing.add_left_cancel ((show z+TreeZ.zeroZ = z from add_zero z).trans he)
      apply ht
      have hh' := congrArg Neg.neg hh
      rw [neg_neg] at hh'
      change -(𝟘 : TreeZ) = t at hh'
      rw [neg_zero] at hh'
      exact hh'.symm
    have hd := p3dtHost_side_base_disjoint r q' z (z+ -t) h h hn hn _ _ hr hq' hz
    have hy : P p r y = y := ff_ray_front_contains_later p v c _ _ (TreeN.le_refl _)
    have hx : P p q' (U t p x) = U t p x := by
      rw [← p3sel_transport_covariant,ff_ray_front_contains_later p v c _ _ (TreeN.le_refl _)]
    exact cnna111_disjoint_fixed_pair p r q' hd y (U t p x) hy hx

def ffRayTranslateExpr (t : TreeZ) : R181ResponseExpr → R181ResponseExpr
  | .unit => .unit
  | .sector a => .sector (r237TranslateAnchor t a)
  | .sum T V => .sum (ffRayTranslateExpr t T) (ffRayTranslateExpr t V)
  | .scale r T => .scale r (ffRayTranslateExpr t T)
  | .product T V => .product (ffRayTranslateExpr t T) (ffRayTranslateExpr t V)

theorem ff_ray_transport_covariance (p : N) (t : TreeZ) (T : R181ResponseExpr) (x : H p) :
    U t p (E p T x) = E p (ffRayTranslateExpr (-t) T) (U t p x) := by
  induction T generalizing x with
  | unit => rfl
  | sector a => exact p3sel_transport_covariant t p a x
  | sum T V ihT ihV =>
    change U t p (omegaHaarCompletion_add p (E p T x) (E p V x)) =
      omegaHaarCompletion_add p (E p (ffRayTranslateExpr (-t) T) (U t p x))
        (E p (ffRayTranslateExpr (-t) V) (U t p x))
    rw [p3sel_transport_add,ihT,ihV]
  | scale r T ih =>
    change U t p (S p r (E p T x)) = S p r (E p (ffRayTranslateExpr (-t) T) (U t p x))
    rw [p3sel_transport_scale,ih]
  | product T V ihT ihV =>
    change U t p (E p T (E p V x)) =
      E p (ffRayTranslateExpr (-t) T) (E p (ffRayTranslateExpr (-t) V) (U t p x))
    rw [ihT,ihV]

def ffRayFiniteSum (p : N) : List (TreeZ × R181ResponseExpr) → H p → H p
  | [], _ => Z p
  | (t,T)::L, x => omegaHaarCompletion_add p (U t p (E p T x)) (ffRayFiniteSum p L x)

def ffRaySumBound : List (TreeZ × R181ResponseExpr) → TreeN
  | [] => o
  | (_,T)::L => TreeN.maxN (ffRayBound T) (ffRaySumBound L)

theorem ff_ray_sum_off_diagonal (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c : C) (L : List (TreeZ × R181ResponseExpr)) (j : TreeN)
    (hj : TreeN.PathLE (ffRaySumBound L) j) :
    let v : N := side z h hn a
    B p (u p v c (s j)) (ffRayFiniteSum p L (u p v c j)) = 𝟘 := by
  let v : N := side z h hn a
  let x := u p v c j
  let y := u p v c (s j)
  change B p y (ffRayFiniteSum p L x) = 𝟘
  induction L with
  | nil => exact omegaHaarCompletion_pair_zero_right p y
  | cons hd L ih =>
    obtain ⟨t,T⟩ := hd
    have hT : TreeN.PathLE (ffRayBound T) j := TreeN.le_trans (TreeN.le_maxN_left _ _) hj
    have hL : TreeN.PathLE (ffRaySumBound L) j := TreeN.le_trans (TreeN.le_maxN_right _ _) hj
    obtain ⟨r,hr⟩ := ff_ray_expr_eventual_scalar p z h hn a c T j hT
    have hE : E p T x = S p r x := hr j (TreeN.le_refl j)
    change B p y (omegaHaarCompletion_add p (U t p (E p T x)) (ffRayFiniteSum p L x)) = 𝟘
    rw [omegaHaarCompletion_pair_add_right,hE,p3sel_transport_scale,omegaHaarCompletion_pair_scale_right,
      ff_ray_transported_off_diagonal p z t h hn a c j,ih hL,mul_zero,add_zero]

theorem ff_ray_with_transport_unit_gap (p : N) (z : TreeZ) (h : TreeN) (hn : h ≠ o)
    (a : Word TreeN) (c d : C) (hc : c ≠ d) (L : List (TreeZ × R181ResponseExpr))
    (j l : TreeN) (hj : TreeN.PathLE (ffRaySumBound L) j) (hl : TreeN.PathLT j l) :
    let v : N := side z h hn a
    let x := u p v c j
    let y := u p v c (s j)
    B p x x = 𝟙 ∧ B p y y = 𝟙 ∧ B p y (D p (E p (ffBufferStep p v o c d l) x) (ffRayFiniteSum p L x)) = 𝟙 := by
  let v : N := side z h hn a
  have hg := ff_buffer_arm_gram p v o c
  refine ⟨hg.1 j,hg.1 (s j),?_⟩
  have he : E p (ffBufferStep p v o c d l) (u p v c j) = u p v c (s j) :=
    ff_buffer_outgoing p v o c d hc l j hl
  change B p (u p v c (s j)) (D p (E p (ffBufferStep p v o c d l) (u p v c j))
    (ffRayFiniteSum p L (u p v c j))) = 𝟙
  rw [he,omegaHaarCompletion_pair_difference_right,hg.1,ff_ray_sum_off_diagonal p z h hn a c L j hj,
    neg_zero,add_zero]

abbrev FFRayTerm := TreeZ × R181ResponseExpr

private theorem ff_ray_transport_opposite (p : N) (t : TreeZ) (T : R181ResponseExpr) (x : H p) :
    E p T (U t p x) = U t p (E p (ffRayTranslateExpr t T) x) := by
  have hh := congrArg (U t p) (ff_ray_transport_covariance p (-t) T (U t p x))
  rw [p3sel_transport_right_inverse,neg_neg,p3sel_transport_inverse] at hh
  exact hh

def ffRayTermProduct (q r : FFRayTerm) : FFRayTerm :=
  (q.1+r.1,.product (ffRayTranslateExpr r.1 q.2) r.2)

private theorem ff_ray_term_product (p : N) (q r : FFRayTerm) (x : H p) :
    U q.1 p (E p q.2 (U r.1 p (E p r.2 x))) =
      U (ffRayTermProduct q r).1 p (E p (ffRayTermProduct q r).2 x) := by
  rw [ff_ray_transport_opposite,p3sel_transport_composition]
  rfl

theorem ff_ray_sum_append (p : N) (L M : List FFRayTerm) (x : H p) :
    ffRayFiniteSum p (appL L M) x =
      omegaHaarCompletion_add p (ffRayFiniteSum p L x) (ffRayFiniteSum p M x) := by
  induction L with
  | nil =>
    change ffRayFiniteSum p M x = omegaHaarCompletion_add p (Z p) _
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right,zero_add]
  | cons q L ih =>
    obtain ⟨t,T⟩ := q
    change omegaHaarCompletion_add p (U t p (E p T x)) (ffRayFiniteSum p (appL L M) x) =
      omegaHaarCompletion_add p (omegaHaarCompletion_add p (U t p (E p T x)) (ffRayFiniteSum p L x))
        (ffRayFiniteSum p M x)
    rw [ih,omegaHaarCompletion_add_assoc]

private theorem ff_ray_expr_zero (p : N) (T : R181ResponseExpr) : E p T (Z p) = Z p := by
  have h := r181ResponseEval_scale p T 𝟘 (Z p)
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
  exact h

private theorem ff_ray_term_over_sum (p : N) (q : FFRayTerm) (L : List FFRayTerm) (x : H p) :
    U q.1 p (E p q.2 (ffRayFiniteSum p L x)) = ffRayFiniteSum p (mapL (ffRayTermProduct q) L) x := by
  induction L with
  | nil =>
    change U q.1 p (E p q.2 (Z p)) = Z p
    rw [ff_ray_expr_zero,p3ar_transport_zero]
  | cons r L ih =>
    obtain ⟨t,T⟩ := r
    change U q.1 p (E p q.2 (omegaHaarCompletion_add p (U t p (E p T x)) (ffRayFiniteSum p L x))) =
      omegaHaarCompletion_add p (U (ffRayTermProduct q (t,T)).1 p
        (E p (ffRayTermProduct q (t,T)).2 x)) (ffRayFiniteSum p (mapL (ffRayTermProduct q) L) x)
    rw [r181ResponseEval_add,p3sel_transport_add,ih]
    rw [← ff_ray_term_product p q (t,T) x]

def ffRaySumProduct (L : List FFRayTerm) (M : List FFRayTerm) : List FFRayTerm :=
  match L with
  | [] => []
  | q::L => appL (mapL (ffRayTermProduct q) M) (ffRaySumProduct L M)

theorem ff_ray_sum_product (p : N) (L M : List FFRayTerm) (x : H p) :
    ffRayFiniteSum p (ffRaySumProduct L M) x = ffRayFiniteSum p L (ffRayFiniteSum p M x) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    obtain ⟨t,T⟩ := q
    change ffRayFiniteSum p (appL (mapL (ffRayTermProduct (t,T)) M) (ffRaySumProduct L M)) x =
      omegaHaarCompletion_add p (U t p (E p T (ffRayFiniteSum p M x)))
        (ffRayFiniteSum p L (ffRayFiniteSum p M x))
    rw [ff_ray_sum_append,ih,← ff_ray_term_over_sum p (t,T) M x]

theorem ff_ray_sum_scale (p : N) (r : TreeR QStar) (L : List FFRayTerm) (x : H p) :
    ffRayFiniteSum p (mapL (fun q => (q.1,.scale r q.2)) L) x = S p r (ffRayFiniteSum p L x) := by
  induction L with
  | nil =>
    change Z p = S p r (Z p)
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero]
  | cons q L ih =>
    obtain ⟨t,T⟩ := q
    change omegaHaarCompletion_add p (U t p (S p r (E p T x)))
      (ffRayFiniteSum p (mapL (fun q => (q.1,.scale r q.2)) L) x) =
      S p r (omegaHaarCompletion_add p (U t p (E p T x)) (ffRayFiniteSum p L x))
    rw [p3sel_transport_scale,ih,omegaHaarCompletion_scale_add]

theorem ff_ray_sum_generators (p : N) (x : H p) (T : R181ResponseExpr) (t : TreeZ) :
    ffRayFiniteSum p [(TreeZ.zeroZ,T)] x = E p T x ∧
    ffRayFiniteSum p [(t,.unit)] x = U t p x := by
  constructor
  · change omegaHaarCompletion_add p (U TreeZ.zeroZ p (E p T x)) (Z p) = _
    rw [ff_ray_transport_id,omegaHaarCompletion_add_zero]
  · change omegaHaarCompletion_add p (U t p x) (Z p) = _
    rw [omegaHaarCompletion_add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ray_bound
#print axioms LocalStar.Rootless.ff_ray_cone_deeper
#print axioms LocalStar.Rootless.ff_ray_front_contains_later
#print axioms LocalStar.Rootless.ff_ray_expr_eventual_scalar
#print axioms LocalStar.Rootless.ff_ray_unit_transfer_gap
#print axioms LocalStar.Rootless.ff_ray_squared_transfer_gap

#print axioms LocalStar.Rootless.ff_ray_transported_off_diagonal
#print axioms LocalStar.Rootless.ff_ray_transport_covariance
#print axioms LocalStar.Rootless.ff_ray_sum_off_diagonal
#print axioms LocalStar.Rootless.ff_ray_with_transport_unit_gap

#print axioms LocalStar.Rootless.ff_ray_sum_append
#print axioms LocalStar.Rootless.ff_ray_sum_product

#print axioms LocalStar.Rootless.ff_ray_sum_scale
#print axioms LocalStar.Rootless.ff_ray_sum_generators
