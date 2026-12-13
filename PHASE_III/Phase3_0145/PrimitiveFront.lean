import Phase3_0144.FrontPackets
import Phase3_0107.ShellWord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "subV" => omegaHaarCompletion_difference
local notation "zV" => omegaHaarCompletion_zero
local notation "cut" => (fun o d w => r249Deep o TreeN.zero d w)
local notation "F" => (fun o g d n w x => p3frontGlobal o g d x n w)

theorem p3pf_child_le (o : Node) (d : TreeN) (w : W) (c : Child (r248Arity TreeN.zero)) :
    OmegaHaarAnchorLE (cut o d (c::w)) (cut o d w) :=
  p3eu_front_child_nested o d w c

theorem p3pf_child_disjoint (o : Node) (d : TreeN) (w : W)
    (a b : Child (r248Arity TreeN.zero)) (hab : a ≠ b) :
    R251EdgeDisjoint (cut o d (a::w)) (cut o d (b::w)) :=
  p3eu_front_siblings_disjoint o d w a b hab

theorem p3pf_children_ne : lch ≠ rch := by
  intro h
  cases congrArg Child.idx h

theorem p3pf_add (o g : Node) (d n : TreeN) (w : W) (x y : H g) :
    F o g d n w (ad g x y) = ad g (F o g d n w x) (F o g d n w y) :=
  p3eu_front_add o g d n w x y

theorem p3pf_scale (o g : Node) (d n : TreeN) (w : W) (k : TreeR QStar) (x : H g) :
    F o g d n w (sc g k x) = sc g k (F o g d n w x) :=
  p3eu_front_scale o g d n w k x

theorem p3pf_symm (o g : Node) (d n : TreeN) (w : W) (x y : H g) :
    ip g (F o g d n w x) y = ip g x (F o g d n w y) :=
  p3eu_front_symm o g d n w x y

theorem p3pf_supported (o g : Node) (d n : TreeN) (w : W) (a : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE (cut o d w) a) (x : H g) :
    P g a (F o g d n w x) = F o g d n w x :=
  p3eu_front_inside o g d n w a ha x

theorem p3pf_absorbs (o g : Node) (d n : TreeN) (w : W) (a : OmegaHaarAnchorIndex)
    (ha : OmegaHaarAnchorLE (cut o d w) a) (x : H g) :
    F o g d n w (P g a x) = F o g d n w x :=
  p3eu_front_absorbs o g d n w a ha x

theorem p3pf_zero (o g : Node) (d n : TreeN) (w : W) : F o g d n w (zV g) = zV g :=
  p3eu_front_zero o g d n w

theorem p3pf_sibling_zero (o g : Node) (d n m : TreeN) (w : W)
    (a b : Child (r248Arity TreeN.zero)) (hab : a ≠ b) (x : H g) :
    F o g d n (a::w) (F o g d m (b::w) x) = zV g :=
  p3eu_front_siblings_zero o g d n m w a b hab x

theorem p3pf_branch (o g : Node) (d n m : TreeN) (w : W) (x : H g) :
    F o g d (TreeN.succ n) w (F o g d m (lch::w) x) =
      F o g d n (lch::w) (F o g d m (lch::w) x) :=
  p3eu_front_product_child o g d n m w x

theorem p3pf_nested (o g : Node) (d n m : TreeN) (w : W) (x : H g)
    (h : TreeN.PathLE n m) : F o g d n w (F o g d m w x) = F o g d m w x :=
  p3eu_front_product o g d n m w h x

theorem p3pf_diff (o g : Node) (d n : TreeN) (w : W) (x y : H g) :
    F o g d n w (subV g x y) = subV g (F o g d n w x) (F o g d n w y) := by
  apply omegaHaarCompletion_pair_ext g
  intro z
  rw [← p3pf_symm,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,p3pf_symm,p3pf_symm]

def p3pfFlip (o g : Node) (d n : TreeN) (w : W) (x : H g) : H g :=
  subV g x (sc g omegaRealTwo (F o g d n w x))

def p3pfWord (o g : Node) (d : TreeN) : TreeN → W → H g → H g
  | [], w, x => R g (cut o d w) x
  | _::n, w, x => p3pfWord o g d n (lch::w) (p3pfWord o g d n (rch::w) x)

private theorem p3pf_scalar_merge (a b x : TreeR QStar) :
    (x + -(omegaRealTwo*b)) + -(omegaRealTwo*a) = x + -(omegaRealTwo*(a+b)) := by
  rw [left_distrib,neg_add,add_assoc,add_comm (-(omegaRealTwo*b)) (-(omegaRealTwo*a))]

theorem p3pf_flip_merge (o g : Node) (d n : TreeN) (w : W) (x : H g) :
    p3pfFlip o g d n (lch::w) (p3pfFlip o g d n (rch::w) x) =
      p3pfFlip o g d (TreeN.succ n) w x := by
  unfold p3pfFlip
  rw [p3pf_diff,p3pf_scale,p3pf_sibling_zero o g d n n w lch rch p3pf_children_ne,
    omegaHaarCompletion_scale_zeroVector]
  apply omegaHaarCompletion_pair_ext g
  intro y
  change ip g y (subV g (subV g x (sc g omegaRealTwo (F o g d n (rch::w) x)))
      (sc g omegaRealTwo (subV g (F o g d n (lch::w) x) (zV g)))) =
    ip g y (subV g x (sc g omegaRealTwo (ad g (F o g d n (lch::w) x) (F o g d n (rch::w) x))))
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_zero_right,neg_zero,add_zero,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right]
  exact p3pf_scalar_merge _ _ _

theorem p3pf_word_step (o g : Node) (d n : TreeN) (w : W) (x : H g) :
    p3pfWord o g d (TreeN.succ n) w x = p3pfFlip o g d (TreeN.succ n) w x := by
  induction n generalizing w x with
  | nil =>
    apply omegaHaarCompletion_pair_ext g
    intro y
    change ip g y (omegaHaarCompletion_responseStep g (cut o d (lch::w)) (cut o d (rch::w)) x) =
      ip g y (subV g x (sc g omegaRealTwo (ad g (P g (cut o d (lch::w)) x) (P g (cut o d (rch::w)) x))))
    rw [omegaHaarCompletion_responseStep_pair_expand,
      omegaHaarCompletion_reminimize_disjoint_zero g _ _ _ (p3pf_child_disjoint o d w lch rch p3pf_children_ne),
      omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
      left_distrib,neg_add,add_comm (ip g y x),add_assoc]
  | cons _ n ih =>
    change p3pfWord o g d (TreeN.succ n) (lch::w) (p3pfWord o g d (TreeN.succ n) (rch::w) x) =
      p3pfFlip o g d (TreeN.succ (TreeN.succ n)) w x
    rw [ih,ih,p3pf_flip_merge]

theorem p3pf_word_pair (o g : Node) (d n : TreeN) (w : W) (x y : H g) :
    ip g (p3pfWord o g d n w x) (p3pfWord o g d n w y) = ip g x y := by
  induction n generalizing w x y with
  | nil => exact omegaHaarCompletion_reflection_pair g _ _ _
  | cons _ n ih =>
    simp only [p3pfWord, ih]


theorem p3pf_nested_reverse (o g : Node) (d n m : TreeN) (w : W) (x : H g)
    (h : TreeN.PathLE n m) : F o g d m w (F o g d n w x) = F o g d m w x :=
  p3eu_front_product_reverse o g d n m w h x

theorem p3pf_word_symm (o g : Node) (d n : TreeN) (w : W) (x y : H g) :
    ip g (p3pfWord o g d n w x) y = ip g x (p3pfWord o g d n w y) := by
  cases n with
  | nil => exact omegaHaarCompletion_reflection_selfAdjoint g _ x y
  | cons _ n =>
    change ip g (p3pfWord o g d (TreeN.succ n) w x) y =
      ip g x (p3pfWord o g d (TreeN.succ n) w y)
    rw [p3pf_word_step,p3pf_word_step]
    unfold p3pfFlip
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,p3pf_symm]

theorem p3pf_word_invol (o g : Node) (d n : TreeN) (w : W) (x : H g) :
    p3pfWord o g d n w (p3pfWord o g d n w x) = x := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [← p3pf_word_symm, p3pf_word_pair]

private theorem p3pf_flip_scalar_comm (a b k x : TreeR QStar) :
    (x + -b) + -(a + -k) = (x + -a) + -(b + -k) := by
  simp only [neg_add,neg_neg,add_assoc]
  rw [add_left_comm (-b) (-a)]

theorem p3pf_flip_comm (o g : Node) (d n m : TreeN) (w : W) (x : H g)
    (h : TreeN.PathLE n m) :
    p3pfFlip o g d n w (p3pfFlip o g d m w x) =
      p3pfFlip o g d m w (p3pfFlip o g d n w x) := by
  unfold p3pfFlip
  rw [p3pf_diff,p3pf_diff,p3pf_scale,p3pf_scale,
    p3pf_nested o g d n m w x h,p3pf_nested_reverse o g d n m w x h]
  apply omegaHaarCompletion_pair_ext g
  intro y
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,left_distrib,mul_neg]
  exact p3pf_flip_scalar_comm _ _ _ _

theorem p3pf_words_comm (o g : Node) (d n m : TreeN) (w : W) (x : H g)
    (h : TreeN.PathLE (TreeN.succ n) (TreeN.succ m)) :
    p3pfWord o g d (TreeN.succ n) w (p3pfWord o g d (TreeN.succ m) w x) =
      p3pfWord o g d (TreeN.succ m) w (p3pfWord o g d (TreeN.succ n) w x) := by
  simp only [p3pf_word_step]
  exact p3pf_flip_comm o g d _ _ w x h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pf_child_le
#print axioms LocalStar.Rootless.p3pf_child_disjoint
#print axioms LocalStar.Rootless.p3pf_children_ne
#print axioms LocalStar.Rootless.p3pf_add
#print axioms LocalStar.Rootless.p3pf_scale
#print axioms LocalStar.Rootless.p3pf_symm
#print axioms LocalStar.Rootless.p3pf_supported
#print axioms LocalStar.Rootless.p3pf_absorbs
#print axioms LocalStar.Rootless.p3pf_zero
#print axioms LocalStar.Rootless.p3pf_sibling_zero
#print axioms LocalStar.Rootless.p3pf_branch
#print axioms LocalStar.Rootless.p3pf_nested
#print axioms LocalStar.Rootless.p3pf_diff
#print axioms LocalStar.Rootless.p3pf_flip_merge
#print axioms LocalStar.Rootless.p3pf_word_step
#print axioms LocalStar.Rootless.p3pf_word_pair
#print axioms LocalStar.Rootless.p3pf_nested_reverse
#print axioms LocalStar.Rootless.p3pf_word_symm
#print axioms LocalStar.Rootless.p3pf_word_invol
#print axioms LocalStar.Rootless.p3pf_flip_comm
#print axioms LocalStar.Rootless.p3pf_words_comm
