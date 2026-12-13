import Phase3_0150.ComplementMatrixUnits
import Phase3_0150.JointResponseMatrixBank

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "K" => p3arK
local notation "J" => p3mxL

theorem ff_joint_layer_pair (p : N) (z : TreeZ) (b : TreeN) (i j : Bool)
    (x y : H p) (hy : K p z b y = y) :
    B p (J p z b i x) (J p z b j y) = if i=j then B p x y else 𝟘 := by
  rw [p3mx_L_adj,p3mx_RL]
  by_cases h : i=j
  · rw [ite_eq_left h,hy,ite_eq_left h]
  · rw [ite_eq_right h,omegaHaarCompletion_pair_zero_right,ite_eq_right h]

def ffJointSimple (p : N) (z : TreeZ) (b : TreeN) (a c : R) (x : H p) : H p :=
  A p (S p a (J p z b false x)) (S p c (J p z b true x))

theorem ff_joint_simple_pair (p : N) (z : TreeZ) (b : TreeN) (a c e f : R)
    (x y : H p) (hy : K p z b y = y) :
    B p (ffJointSimple p z b a c x) (ffJointSimple p z b e f y) =
      (a*e+c*f)*B p x y := by
  unfold ffJointSimple
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]
  simp only [ff_joint_layer_pair p z b false false x y hy,ff_joint_layer_pair p z b false true x y hy,
    ff_joint_layer_pair p z b true false x y hy,ff_joint_layer_pair p z b true true x y hy,
    Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,mul_zero,zero_add,add_zero]
  rw [← mul_assoc,← mul_assoc,← right_distrib]

def ffJointDefect (p : N) (z : TreeZ) (b : TreeN) (i : Bool) (n : TreeN) : H p :=
  J p z b i (p3jdDefectVector p z b n)

private theorem ffJointDefectFixed (p : N) (z : TreeZ) (b n : TreeN) :
    K p z b (p3jdDefectVector p z b n) = p3jdDefectVector p z b n := by
  exact p3jd_defect_fixes p z b n

theorem ff_joint_defect_gram (p : N) (z : TreeZ) (b : TreeN) (i j : Bool) (n m : TreeN) :
    B p (ffJointDefect p z b i n) (ffJointDefect p z b j m) =
      if i=j then (if n=m then 𝟙 else 𝟘) else 𝟘 := by
  unfold ffJointDefect
  rw [ff_joint_layer_pair p z b i j _ _ (ffJointDefectFixed p z b m)]
  by_cases h : i=j
  · by_cases hm : n=m
    · subst m
      simp only [h,ite_true,p3jd_defect_unit]
    · simp only [h,hm,ite_true,ite_false,p3jd_defect_orthogonal p z b n m hm]
  · simp only [h,ite_false]

def ffJointSwap (p : N) (d x : H p) : H p := D p x (p3jrDyad p d d x)

private def q0 : PE := PE.var TreeN.zero
private def q1 : PE := PE.var TreeN.one
private def q2 : PE := PE.var (TreeN.succ TreeN.one)

private theorem ffJointSwapCert : polyCheck
    ((q0 + -(q2*q1)) + -(q1*(q2 + -(q2*(PE.one+PE.one))))) q0 = true := by decide +kernel

theorem ff_joint_swap_pair (p : N) (d x y : H p) (hd : B p d d = 𝟙+𝟙) :
    B p (ffJointSwap p d x) (ffJointSwap p d y) = B p x y := by
  unfold ffJointSwap p3jrDyad
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p x d,hd]
  exact polyCheck_sound (ρ := lookup [B p x y,B p d x,B p d y]) ffJointSwapCert

theorem ff_joint_swap_left (p : N) (a b : H p) (ha : B p a a = 𝟙)
    (hab : B p b a = 𝟘) : ffJointSwap p (D p a b) a = b := by
  have hd : B p (D p a b) a = 𝟙 := by
    rw [omegaHaarCompletion_pair_difference_left,ha,hab,neg_zero,add_zero]
  unfold ffJointSwap p3jrDyad
  rw [hd,omegaHaarCompletion_scale_one]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem ff_joint_swap_pass (p : N) (a b x : H p)
    (ha : B p a x = 𝟘) (hb : B p b x = 𝟘) :
    ffJointSwap p (D p a b) x = x := by
  unfold ffJointSwap p3jrDyad
  rw [omegaHaarCompletion_pair_difference_left,ha,hb,neg_zero,add_zero,
    omegaHaarCompletion_scale_zero,p3gp_difference_zero_right]

def ffJointGate (p : N) (z : TreeZ) (b n : TreeN) (x : H p) : H p :=
  ffJointSwap p (D p (ffJointDefect p z b false n) (ffJointDefect p z b true n)) x

theorem ff_joint_gate_select (p : N) (z : TreeZ) (b n : TreeN) :
    ffJointGate p z b n (ffJointDefect p z b false n) = ffJointDefect p z b true n := by
  unfold ffJointGate
  apply ff_joint_swap_left
  · rw [ff_joint_defect_gram,ite_eq_left (rfl : false=false),ite_eq_left (rfl : n=n)]
  · simp only [ff_joint_defect_gram,Bool.true_eq_false,ite_false]

theorem ff_joint_gate_pass (p : N) (z : TreeZ) (b n m : TreeN) (h : n≠m) (i : Bool) :
    ffJointGate p z b n (ffJointDefect p z b i m) = ffJointDefect p z b i m := by
  unfold ffJointGate
  apply ff_joint_swap_pass
  · cases i
    · rw [ff_joint_defect_gram,ite_eq_left (rfl : false=false),ite_eq_right h]
    · simp only [ff_joint_defect_gram,Bool.false_eq_true,ite_false]
  · cases i
    · simp only [ff_joint_defect_gram,Bool.true_eq_false,ite_false]
    · rw [ff_joint_defect_gram,ite_eq_left (rfl : true=true),ite_eq_right h]

theorem ff_joint_gate_pair (p : N) (z : TreeZ) (b n : TreeN) (x y : H p) :
    B p (ffJointGate p z b n x) (ffJointGate p z b n y) = B p x y := by
  unfold ffJointGate
  apply ff_joint_swap_pair
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    ff_joint_defect_gram,ite_true,
    Bool.false_eq_true,Bool.true_eq_false,ite_false,
    neg_zero,add_zero,zero_add,neg_neg]

theorem ff_joint_pointer_dark (p : N) (z : TreeZ) (b n : TreeN) :
    K p (z+TreeZ.oneZ) b (ffJointDefect p z b false n) = Z p := by
  change K p (z+TreeZ.oneZ) b (K p z b (p3jdDefectVector p z b n)) = Z p
  exact (p3ao_layers_disjoint p z b (p3jdDefectVector p z b n)).2

theorem ff_joint_pointer_fixed (p : N) (z : TreeZ) (b n : TreeN) :
    K p (z+TreeZ.oneZ) b (ffJointDefect p z b true n) = ffJointDefect p z b true n := by
  unfold ffJointDefect p3mxL p3aoF
  rw [← p3ao_layer_transport,p3ao_layer_idem]

theorem ff_joint_gate_pointer (p : N) (z : TreeZ) (b n m : TreeN) :
    K p (z+TreeZ.oneZ) b (ffJointGate p z b n (ffJointDefect p z b false m)) =
      if n=m then ffJointDefect p z b true m else Z p := by
  by_cases h : n=m
  · subst m
    rw [ff_joint_gate_select,ff_joint_pointer_fixed,ite_eq_left rfl]
  · rw [ff_joint_gate_pass p z b n m h false,ff_joint_pointer_dark,ite_eq_right h]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_joint_layer_pair
#print axioms LocalStar.Rootless.ff_joint_simple_pair
#print axioms LocalStar.Rootless.ff_joint_defect_gram
#print axioms LocalStar.Rootless.ff_joint_swap_pair
#print axioms LocalStar.Rootless.ff_joint_swap_left
#print axioms LocalStar.Rootless.ff_joint_swap_pass
#print axioms LocalStar.Rootless.ff_joint_gate_select
#print axioms LocalStar.Rootless.ff_joint_gate_pass
#print axioms LocalStar.Rootless.ff_joint_gate_pair
#print axioms LocalStar.Rootless.ff_joint_pointer_dark
#print axioms LocalStar.Rootless.ff_joint_pointer_fixed
#print axioms LocalStar.Rootless.ff_joint_gate_pointer
