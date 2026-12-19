import Phase3_0172.GenesisBilateralBuffer
import Phase3_0189.GenesisDRPExclusiveRecord
import Phase3_0190.GenesisFoilResidualRace
import LocalStar.InformationFibers

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CoupledPreparationDraft

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => r181ResponseEval

private theorem difference_common_add (p : N) (r u v : H p) :
    D p (A p r u) (A p r v) = D p u v := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
    neg_add,add_add_add_comm,add_neg_cancel,zero_add]

theorem additive_source_read_difference (p : N) (T : H p → H p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (L : OmegaHaarAnchorIndex) (r u v : H p) :
    D p (P p L (T (A p r u))) (P p L (T (A p r v))) =
      D p (P p L (T u)) (P p L (T v)) := by
  rw [ha r u,ha r v,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add]
  exact difference_common_add p _ _ _

theorem additive_source_variation_iff (p : N) (T : H p → H p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (L : OmegaHaarAnchorIndex) (r u v : H p) :
    P p L (T (A p r u)) = P p L (T (A p r v)) ↔ P p L (T u) = P p L (T v) := by
  calc
    _ ↔ D p (P p L (T (A p r u))) (P p L (T (A p r v))) = Z p :=
      (omegaHaarCompletion_difference_zero_iff p _ _).symm
    _ ↔ D p (P p L (T u)) (P p L (T v)) = Z p := by
      rw [additive_source_read_difference p T ha L r u v]
    _ ↔ _ := omegaHaarCompletion_difference_zero_iff p _ _

theorem additive_dark_detector_no_variation (p : N) (T : H p → H p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (L : OmegaHaarAnchorIndex) (r u v : H p)
    (hu : P p L (T u) = Z p) (hv : P p L (T v) = Z p) :
    P p L (T (A p r u)) = P p L (T (A p r v)) :=
  (additive_source_variation_iff p T ha L r u v).mpr (hu.trans hv.symm)

theorem additive_dark_detector_no_calibrated_pair (p : N) (T : H p → H p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (L R : OmegaHaarAnchorIndex) (r u v : H p)
    (hu : P p L (T (A p r u)) ≠ Z p ∧ P p R (T (A p r u)) = Z p)
    (hv : P p L (T (A p r v)) = Z p ∧ P p R (T (A p r v)) ≠ Z p) :
    (¬ (P p L (T u) = Z p ∧ P p L (T v) = Z p)) ∧
    (¬ (P p R (T u) = Z p ∧ P p R (T v) = Z p)) := by
  constructor
  · intro hd
    exact hu.1 ((additive_dark_detector_no_variation p T ha L r u v hd.1 hd.2).trans hv.1)
  · intro hd
    exact hv.2 ((additive_dark_detector_no_variation p T ha R r u v hd.1 hd.2).symm.trans hu.2)

theorem projected_dynamics_add_on_image (p : N) (T G : H p → H p)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (L : OmegaHaarAnchorIndex) (hg : ∀ x, G (P p L x) = P p L (T x)) (x y : H p) :
    G (A p (P p L x) (P p L y)) = A p (G (P p L x)) (G (P p L y)) := by
  rw [← omegaHaarCompletion_reminimize_add p L x y,hg (A p x y),ha x y,
    omegaHaarCompletion_reminimize_add,hg x,hg y]

theorem projected_dynamics_scale_on_image (p : N) (T G : H p → H p)
    (hs : ∀ a x, T (S p a x) = S p a (T x))
    (L : OmegaHaarAnchorIndex) (hg : ∀ x, G (P p L x) = P p L (T x)) (a : F) (x : H p) :
    G (S p a (P p L x)) = S p a (G (P p L x)) := by
  rw [← omegaHaarCompletion_reminimize_scale p L x a,hg (S p a x),hs a x,
    omegaHaarCompletion_reminimize_scale,hg x]

def mode (p v : N) (b : TreeN) (c : Child (r248Arity b)) (k : TreeN) : H p :=
  ffBufferMode p v b (ffBufferWord b c k)

def twoTicks (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (x : H p) : H p :=
  E p (ffBufferStep p v b c d (s o)) (E p (ffBufferStep p v b c d (s o)) x)

theorem two_ticks_routes (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (hc : c ≠ d) :
    twoTicks p v b c d (mode p v b d o) = mode p v b c (s o) ∧
    twoTicks p v b c d (mode p v b d (s o)) = mode p v b c o := by
  unfold twoTicks mode
  constructor
  · exact (congrArg (E p (ffBufferStep p v b c d (s o)))
      (ff_buffer_admit p v b c d hc (s o))).trans
      (ff_buffer_outgoing p v b c d hc (s o) o (TreeN.zero_lt_succ o))
  · exact (congrArg (E p (ffBufferStep p v b c d (s o)))
      (ff_buffer_incoming p v b c d hc (s o) o (TreeN.zero_lt_succ o))).trans
      (ff_buffer_admit p v b c d hc (s o))

theorem same_arm_mixed_routes (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (a e : F) :
    twoTicks p v b c d (A p (S p a (mode p v b d o)) (S p e (mode p v b d (s o)))) =
      A p (S p a (mode p v b c (s o))) (S p e (mode p v b c o)) := by
  have h := two_ticks_routes p v b c d hc
  have hadd (x y : H p) : twoTicks p v b c d (A p x y) =
      A p (twoTicks p v b c d x) (twoTicks p v b c d y) := by
    unfold twoTicks
    rw [r181ResponseEval_add,r181ResponseEval_add]
  have hscale (k : F) (x : H p) : twoTicks p v b c d (S p k x) =
      S p k (twoTicks p v b c d x) := by
    unfold twoTicks
    rw [r181ResponseEval_scale,r181ResponseEval_scale]
  rw [hadd,hscale,hscale,h.1,h.2]

theorem same_arm_mixed_read (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c.idx ≠ d.idx) (a e : F) :
    let x := A p (S p a (mode p v b d o)) (S p e (mode p v b d (s o)))
    let y := twoTicks p v b c d x
    P p (ffBufferRead v b c) x = Z p ∧
    P p (ffBufferRead v b c) y = y ∧ P p (ffBufferRead v b d) y = Z p ∧
    B p (mode p v b c (s o)) y = a ∧ B p (mode p v b c o) y = e := by
  dsimp only
  have hn : c ≠ d := fun h => hc (congrArg Child.idx h)
  rw [same_arm_mixed_routes p v b c d hn a e]
  unfold mode
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,ff_buffer_read_cross p v b c d hc o,
      ff_buffer_read_cross p v b c d hc (s o),omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,ff_buffer_read_same,ff_buffer_read_same]
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,ff_buffer_read_cross p v b d c (Ne.symm hc) (s o),
      ff_buffer_read_cross p v b d c (Ne.symm hc) o,omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
  · rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,(ff_buffer_arm_gram p v b c).1 (s o),
      (ff_buffer_arm_gram p v b c).2 (s o) o (TreeN.succ_ne_zero o),mul_one,mul_zero,add_zero]
  · rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,(ff_buffer_arm_gram p v b c).2 o (s o)
        (Ne.symm (TreeN.succ_ne_zero o)),(ff_buffer_arm_gram p v b c).1 o,mul_zero,mul_one,zero_add]

theorem same_arm_mixed_exclusive (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c.idx ≠ d.idx) (a e : F) (ha : a ≠ 𝟘) (he : e ≠ 𝟘) :
    let x := A p (S p a (mode p v b d o)) (S p e (mode p v b d (s o)))
    let y := twoTicks p v b c d x
    P p (ffBufferRead v b c) y ≠ Z p ∧ P p (ffBufferRead v b d) y = Z p ∧
    B p (mode p v b c (s o)) y ≠ 𝟘 ∧ B p (mode p v b c o) y ≠ 𝟘 := by
  dsimp only
  have h := same_arm_mixed_read p v b c d hc a e
  dsimp only at h
  refine ⟨?_,h.2.2.1,fun hz => ha (h.2.2.2.1.symm.trans hz),
    fun hz => he (h.2.2.2.2.symm.trans hz)⟩
  intro hz
  have hy := h.2.1.symm.trans hz
  have hz' := h.2.2.2.1
  rw [hy,omegaHaarCompletion_pair_zero_right] at hz'
  exact ha hz'.symm

end LocalStar.Rootless.CoupledPreparationDraft

namespace LocalStar.Rootless.JointModePreparationDraft

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => (s o)
local notation "i2" => (s i1)
local notation "i3" => (s i2)
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => r181ResponseEval
local notation "M" => CoupledPreparationDraft.mode

private def swapExpr (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (i j : TreeN) : R181ResponseExpr :=
  ffBufferSwap p v b (ffBufferWord b c i) (ffBufferWord b d j)

private theorem swap_forward (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (i j : TreeN) : E p (swapExpr p v b c d i j) (M p v b c i) = M p v b d j := by
  unfold swapExpr CoupledPreparationDraft.mode
  rw [ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 i)]
  exact ff_joint_swap_left p _ _ ((ff_buffer_arm_gram p v b c).1 i)
    (ff_buffer_arms_orthogonal p v b d c (Ne.symm hc) j i)

private theorem swap_pass (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (i j : TreeN) (x : H p) (hc : B p (M p v b c i) x = 𝟘)
    (hd : B p (M p v b d j) x = 𝟘) : E p (swapExpr p v b c d i j) x = x := by
  unfold swapExpr
  rw [ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 i)]
  exact ff_joint_swap_pass p _ _ _ hc hd

private theorem swap_pair (p v : N) (b : TreeN) (c d : Child (r248Arity b))
    (hc : c ≠ d) (i j : TreeN) (x y : H p) :
    B p (E p (swapExpr p v b c d i j) x) (E p (swapExpr p v b c d i j) y) = B p x y := by
  unfold swapExpr
  rw [ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 i),
    ff_buffer_eval_swap p v b _ _ _ ((ff_buffer_arm_gram p v b c).1 i)]
  apply ff_joint_swap_pair
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,(ff_buffer_arm_gram p v b c).1 i,
    (ff_buffer_arm_gram p v b d).1 j,ff_buffer_arms_orthogonal p v b c d hc,
    ff_buffer_arms_orthogonal p v b d c (Ne.symm hc),neg_zero,add_zero,zero_add,neg_neg]

def jointIndex (src det : Bool) : TreeN :=
  if src then (if det then i3 else i2) else (if det then i1 else o)

def preparation (p v : N) (b : TreeN) (h : Child (r248Arity b)) (src det : Bool) : H p :=
  M p v b h (jointIndex src det)

def gate (p v : N) (b : TreeN) (h l r : Child (r248Arity b)) : R181ResponseExpr :=
  .product (swapExpr p v b h r i3 o) (swapExpr p v b h l i2 o)

theorem gate_pair (p v : N) (b : TreeN) (h l r : Child (r248Arity b))
    (hl : h ≠ l) (hr : h ≠ r) (x y : H p) :
    B p (E p (gate p v b h l r) x) (E p (gate p v b h l r) y) = B p x y := by
  change B p (E p (swapExpr p v b h r i3 o) (E p (swapExpr p v b h l i2 o) x))
    (E p (swapExpr p v b h r i3 o) (E p (swapExpr p v b h l i2 o) y)) = B p x y
  rw [swap_pair p v b h r hr,swap_pair p v b h l hl]

theorem gate_absent (p v : N) (b : TreeN) (h l r : Child (r248Arity b))
    (hl : h ≠ l) (hr : h ≠ r) (det : Bool) :
    E p (gate p v b h l r) (preparation p v b h false det) = preparation p v b h false det := by
  have pass (k : TreeN) (h2 : i2 ≠ k) (h3 : i3 ≠ k) :
      E p (gate p v b h l r) (M p v b h k) = M p v b h k := by
    change E p (swapExpr p v b h r i3 o) (E p (swapExpr p v b h l i2 o) (M p v b h k)) = _
    rw [swap_pass p v b h l i2 o (M p v b h k) ((ff_buffer_arm_gram p v b h).2 i2 k h2)
      (ff_buffer_arms_orthogonal p v b l h (Ne.symm hl) o k)]
    exact swap_pass p v b h r i3 o _ ((ff_buffer_arm_gram p v b h).2 i3 k h3)
      (ff_buffer_arms_orthogonal p v b r h (Ne.symm hr) o k)
  cases det
  · exact pass o (by decide) (by decide)
  · exact pass i1 (by decide) (by decide)

theorem gate_present (p v : N) (b : TreeN) (h l r : Child (r248Arity b))
    (hl : h ≠ l) (hr : h ≠ r) (hlr : l ≠ r) :
    E p (gate p v b h l r) (preparation p v b h true false) = M p v b l o ∧
    E p (gate p v b h l r) (preparation p v b h true true) = M p v b r o := by
  constructor
  · change E p (swapExpr p v b h r i3 o) (E p (swapExpr p v b h l i2 o) (M p v b h i2)) = _
    rw [swap_forward p v b h l hl]
    exact swap_pass p v b h r i3 o _ (ff_buffer_arms_orthogonal p v b h l hl i3 o)
      (ff_buffer_arms_orthogonal p v b r l (Ne.symm hlr) o o)
  · change E p (swapExpr p v b h r i3 o) (E p (swapExpr p v b h l i2 o) (M p v b h i3)) = _
    rw [swap_pass p v b h l i2 o (M p v b h i3) ((ff_buffer_arm_gram p v b h).2 i2 i3 (by decide))
      (ff_buffer_arms_orthogonal p v b l h (Ne.symm hl) o i3)]
    exact swap_forward p v b h r hr i3 o

theorem preparation_dark (p v : N) (b : TreeN) (h l r : Child (r248Arity b))
    (hl : l.idx ≠ h.idx) (hr : r.idx ≠ h.idx) (src det : Bool) :
    P p (ffBufferRead v b l) (preparation p v b h src det) = Z p ∧
    P p (ffBufferRead v b r) (preparation p v b h src det) = Z p ∧
    B p (preparation p v b h src det) (preparation p v b h src det) = 𝟙 :=
  ⟨ff_buffer_read_cross p v b l h hl _,ff_buffer_read_cross p v b r h hr _,
    (ff_buffer_arm_gram p v b h).1 _⟩

theorem source_off_dark (p v : N) (b : TreeN) (h l r : Child (r248Arity b))
    (hl : l.idx ≠ h.idx) (hr : r.idx ≠ h.idx) (det : Bool) :
    let x := E p (gate p v b h l r) (preparation p v b h false det)
    P p (ffBufferRead v b l) x = Z p ∧ P p (ffBufferRead v b r) x = Z p := by
  dsimp only
  rw [gate_absent p v b h l r (fun e => hl (congrArg Child.idx e.symm))
    (fun e => hr (congrArg Child.idx e.symm)) det]
  exact ⟨(preparation_dark p v b h l r hl hr false det).1,
    (preparation_dark p v b h l r hl hr false det).2.1⟩

theorem source_on_mixed_reads (p v : N) (b : TreeN) (h l r : Child (r248Arity b))
    (hl : h ≠ l) (hr : h ≠ r) (hlr : l.idx ≠ r.idx) (a e : F) :
    let x := E p (gate p v b h l r) (A p (S p a (preparation p v b h true false))
      (S p e (preparation p v b h true true)))
    P p (ffBufferRead v b l) x = S p a (M p v b l o) ∧
    P p (ffBufferRead v b r) x = S p e (M p v b r o) := by
  dsimp only
  have hg := gate_present p v b h l r hl hr (fun e => hlr (congrArg Child.idx e))
  rw [r181ResponseEval_add,r181ResponseEval_scale,r181ResponseEval_scale,hg.1,hg.2]
  unfold CoupledPreparationDraft.mode
  constructor
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,ff_buffer_read_same,ff_buffer_read_cross p v b l r hlr o,
      omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
  · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_scale,ff_buffer_read_cross p v b r l (Ne.symm hlr) o,
      ff_buffer_read_same,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem joint_encoding_rectangle_ne (p v : N) (b : TreeN) (h : Child (r248Arity b)) :
    A p (preparation p v b h true false) (preparation p v b h false true) ≠
    A p (preparation p v b h true true) (preparation p v b h false false) := by
  intro he
  have hh := congrArg (B p (M p v b h i2)) he
  change B p (M p v b h i2) (A p (M p v b h i2) (M p v b h i1)) =
    B p (M p v b h i2) (A p (M p v b h i3) (M p v b h o)) at hh
  unfold CoupledPreparationDraft.mode at hh
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    (ff_buffer_arm_gram p v b h).1 i2,(ff_buffer_arm_gram p v b h).2 i2 i1 (by decide),
    (ff_buffer_arm_gram p v b h).2 i2 i3 (by decide),
    (ff_buffer_arm_gram p v b h).2 i2 o (by decide),add_zero,add_zero] at hh
  exact TreeR.zero_ne_one hh.symm

end LocalStar.Rootless.JointModePreparationDraft
