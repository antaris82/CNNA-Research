import Phase3_0173.GenesisLateralCaptureLaws
import Phase3_0172.GenesisLateralCapture

open CSR CRing TreeR TOField
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "P" => omegaHaarCompletion_reminimize
local notation "L" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn

theorem ff_lateral_limit_adjoint (p : N) (g : FFLateralSite) (r : Bool) (x y : H p) :
    B p (L p g r x) y = B p x (L p g (!r) y) := by
  have h := ff_lateral_limit_pair p g r x (L p g (!r) y)
  have hi : L p g r (L p g (!r) y) = y := by
    cases r
    · exact ff_lateral_limit_inverse p g true y
    · exact ff_lateral_limit_inverse p g false y
  rw [hi] at h
  exact h

theorem ff_lateral_other_cut_fixed (p : N) (g : FFLateralSite) (r : Bool)
    (c : Child (r248Arity g.arity)) (hc : c.idx ≠ g.out.idx) (hd : c.idx ≠ g.inlet.idx) (x : H p) :
    L p g r (P p (ffBufferRead g.node g.arity c) x) = P p (ffBufferRead g.node g.arity c) x := by
  apply ff_lateral_limit_off_bank
  intro j
  have hh₁ := ff_buffer_read_cross p g.node g.arity c g.out hc j
  have hh₂ := ff_buffer_read_cross p g.node g.arity c g.inlet hd j
  change P p (ffBufferRead g.node g.arity c) (X p g j) = Z p at hh₁
  change P p (ffBufferRead g.node g.arity c) (Y p g j) = Z p at hh₂
  constructor
  · rw [← omegaHaarCompletion_reminimize_selfAdjoint,hh₁,omegaHaarCompletion_pair_zero_left]
  · rw [← omegaHaarCompletion_reminimize_selfAdjoint,hh₂,omegaHaarCompletion_pair_zero_left]

theorem ff_lateral_other_cut_unchanged (p : N) (g : FFLateralSite) (r : Bool)
    (c : Child (r248Arity g.arity)) (hc : c.idx ≠ g.out.idx) (hd : c.idx ≠ g.inlet.idx) (x : H p) :
    P p (ffBufferRead g.node g.arity c) (L p g r x) = P p (ffBufferRead g.node g.arity c) x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_comm,
    ff_lateral_limit_adjoint,ff_lateral_other_cut_fixed p g (!r) c hc hd,
    omegaHaarCompletion_pair_comm p x,omegaHaarCompletion_reminimize_selfAdjoint]

structure FFPairedLateralSite where
  first : FFLateralSite
  secondOut : Child (r248Arity first.arity)
  secondIn : Child (r248Arity first.arity)
  secondSeparate : secondOut.idx ≠ secondIn.idx
  outOut : first.out.idx ≠ secondOut.idx
  outIn : first.out.idx ≠ secondIn.idx
  inOut : first.inlet.idx ≠ secondOut.idx
  inIn : first.inlet.idx ≠ secondIn.idx

def FFPairedLateralSite.second (g : FFPairedLateralSite) : FFLateralSite :=
  ⟨g.first.z,g.first.height,g.first.side,g.first.address,g.first.arity,g.secondOut,g.secondIn,g.secondSeparate⟩

def ffPairedLateralStep (p : N) (g : FFPairedLateralSite) (x : H p) : H p :=
  L p g.second false (L p g.first false x)

def ffPairedLateralCut (p : N) (g : FFPairedLateralSite) (x : H p) : H p :=
  A p (P p (ffComplexCut g.first) x) (P p (ffComplexCut g.second) x)

private theorem ff_paired_cut_separated (g : FFPairedLateralSite) :
    R251EdgeDisjoint (ffComplexCut g.first) (ffComplexCut g.second) :=
  cnna111_sibling_anchors_disjoint g.first.node g.first.arity g.first.out.idx g.secondOut.idx g.outOut

private theorem ff_paired_cut_separated_rev (g : FFPairedLateralSite) :
    R251EdgeDisjoint (ffComplexCut g.second) (ffComplexCut g.first) :=
  cnna111_sibling_anchors_disjoint g.first.node g.first.arity g.secondOut.idx g.first.out.idx (Ne.symm g.outOut)

theorem ff_paired_cut_idem (p : N) (g : FFPairedLateralSite) (x : H p) :
    ffPairedLateralCut p g (ffPairedLateralCut p g x) = ffPairedLateralCut p g x := by
  have h₁ := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (ff_paired_cut_separated g)
  have h₂ := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (ff_paired_cut_separated_rev g)
  change P p (ffComplexCut g.first) (P p (ffComplexCut g.second) x) = Z p at h₁
  change P p (ffComplexCut g.second) (P p (ffComplexCut g.first) x) = Z p at h₂
  unfold ffPairedLateralCut
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_idem,h₁,h₂,
    omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

private theorem ff_paired_step_cross_first (p : N) (g : FFPairedLateralSite) (x : H p) :
    P p (ffComplexCut g.first) (L p g.second false x) = P p (ffComplexCut g.first) x :=
  ff_lateral_other_cut_unchanged p g.second false g.first.out g.outOut g.outIn x

private theorem ff_paired_step_cross_second (p : N) (g : FFPairedLateralSite) (x : H p) :
    P p (ffComplexCut g.second) (L p g.first false x) = P p (ffComplexCut g.second) x :=
  ff_lateral_other_cut_unchanged p g.first false g.secondOut (Ne.symm g.outOut) (Ne.symm g.inOut) x

private theorem ff_paired_in2_fixed (p : N) (g : FFPairedLateralSite) (r : Bool) (j : TreeN) :
    L p g.first r (Y p g.second j) = Y p g.second j := by
  have hf := ff_buffer_read_same p g.first.node g.first.arity g.secondIn j
  change P p (ffBufferRead g.first.node g.first.arity g.secondIn) (Y p g.second j) = Y p g.second j at hf
  conv => lhs; arg 4; rw [← hf]
  exact (ff_lateral_other_cut_fixed p g.first r g.secondIn (Ne.symm g.outIn) (Ne.symm g.inIn) _).trans hf

theorem ff_paired_lateral_entry (p : N) (g : FFPairedLateralSite) (x : H p) :
    ffPairedLateralCut p g (ffPairedLateralStep p g (D p x (ffPairedLateralCut p g x))) =
      A p (S p (B p (Y p g.first o) x) (X p g.first o))
          (S p (B p (Y p g.second o) x) (X p g.second o)) := by
  let z := D p x (ffPairedLateralCut p g x)
  have h₁ := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (ff_paired_cut_separated g)
  have h₂ := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x (ff_paired_cut_separated_rev g)
  change P p (ffComplexCut g.first) (P p (ffComplexCut g.second) x) = Z p at h₁
  change P p (ffComplexCut g.second) (P p (ffComplexCut g.first) x) = Z p at h₂
  have h₃ : P p (ffComplexCut g.first) z = Z p := by
    unfold z ffPairedLateralCut
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_reminimize_idem,h₁,omegaHaarCompletion_add_zero]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl
  have h₄ : P p (ffComplexCut g.second) z = Z p := by
    unfold z ffPairedLateralCut
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_reminimize_idem,h₂,omegaHaarCompletion_zero_add]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).2 rfl
  have hd₁ : P p (ffComplexCut g.first) (Y p g.first o) = Z p :=
    ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.first.inlet g.first.separate o
  have hd₂ : P p (ffComplexCut g.second) (Y p g.second o) = Z p :=
    ff_buffer_read_cross p g.second.node g.second.arity g.second.out g.second.inlet g.second.separate o
  have he₁ : P p (ffComplexCut g.second) (Y p g.first o) = Z p :=
    ff_buffer_read_cross p g.first.node g.first.arity g.secondOut g.first.inlet (Ne.symm g.inOut) o
  have he₂ : P p (ffComplexCut g.first) (Y p g.second o) = Z p :=
    ff_buffer_read_cross p g.first.node g.first.arity g.first.out g.secondIn g.outIn o
  have pair_z (v : H p) (h₁ : P p (ffComplexCut g.first) v = Z p)
      (h₂ : P p (ffComplexCut g.second) v = Z p) : B p v z = B p v x := by
    unfold z ffPairedLateralCut
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      ← omegaHaarCompletion_reminimize_selfAdjoint p (ffComplexCut g.first) v x,
      ← omegaHaarCompletion_reminimize_selfAdjoint p (ffComplexCut g.second) v x,
      h₁,h₂,omegaHaarCompletion_pair_zero_left,add_zero,neg_zero,add_zero]
  have hpre : B p (Y p g.second o) (L p g.first false z) = B p (Y p g.second o) z := by
    rw [omegaHaarCompletion_pair_comm,ff_lateral_limit_adjoint]
    change B p z (L p g.first true (Y p g.second o)) = B p (Y p g.second o) z
    rw [ff_paired_in2_fixed p g true o,omegaHaarCompletion_pair_comm]
  change A p (P p (ffComplexCut g.first) (L p g.second false (L p g.first false z)))
    (P p (ffComplexCut g.second) (L p g.second false (L p g.first false z))) = _
  rw [ff_paired_step_cross_first,ff_complex_dark_transfer p g.first z h₃,
    ff_complex_dark_transfer p g.second (L p g.first false z)
      ((ff_paired_step_cross_second p g z).trans h₄),hpre,pair_z _ hd₁ he₁,pair_z _ he₂ hd₂]

def ffPairedEntry (p : N) (g : FFPairedLateralSite) (x : H p) : H p :=
  ffPairedLateralCut p g (ffPairedLateralStep p g (D p x (ffPairedLateralCut p g x)))

def ffPairedQuarter (p : N) (u v x : H p) : H p :=
  A p (S p (B p u x) v) (S p (-B p v x) u)

def ffPairedPlane (p : N) (u v x : H p) : H p :=
  A p (S p (B p u x) u) (S p (B p v x) v)

private theorem ff_paired_linear_coordinates (p : N) (u v : H p)
    (hu : B p u u = 𝟙) (hv : B p v v = 𝟙) (hc : B p u v = 𝟘)
    (a b : TreeR QStar) :
    B p u (A p (S p a u) (S p b v)) = a ∧
    B p v (A p (S p a u) (S p b v)) = b := by
  have hc' : B p v u = 𝟘 := (omegaHaarCompletion_pair_comm p v u).trans hc
  constructor
  · rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,hu,hc,mul_one,mul_zero,add_zero]
  · rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,hv,hc',mul_zero,mul_one,zero_add]

private theorem ff_paired_quarter_coordinates (p : N) (u v x : H p)
    (hu : B p u u = 𝟙) (hv : B p v v = 𝟙) (hc : B p u v = 𝟘) :
    B p u (ffPairedQuarter p u v x) = -B p v x ∧
      B p v (ffPairedQuarter p u v x) = B p u x := by
  unfold ffPairedQuarter
  rw [omegaHaarCompletion_add_comm p (S p (B p u x) v)]
  exact ff_paired_linear_coordinates p u v hu hv hc _ _

theorem ff_paired_quarter_square (p : N) (u v x : H p)
    (hu : B p u u = 𝟙) (hv : B p v v = 𝟙) (hc : B p u v = 𝟘) :
    ffPairedQuarter p u v (ffPairedQuarter p u v x) = S p (-𝟙) (ffPairedPlane p u v x) := by
  have h := ff_paired_quarter_coordinates p u v x hu hv hc
  unfold ffPairedPlane
  change A p (S p (B p u (ffPairedQuarter p u v x)) v)
    (S p (-B p v (ffPairedQuarter p u v x)) u) = _
  rw [h.1,h.2,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_scale_mul,neg_mul,neg_mul,one_mul,one_mul,omegaHaarCompletion_add_comm]

private theorem ff_paired_out_orthogonal (p : N) (g : FFPairedLateralSite) :
    B p (X p g.first o) (X p g.second o) = 𝟘 :=
  ff_buffer_arms_orthogonal p g.first.node g.first.arity g.first.out g.secondOut
    (fun h => g.outOut (congrArg Child.idx h)) o o

private theorem ff_paired_in_orthogonal (p : N) (g : FFPairedLateralSite) :
    B p (Y p g.first o) (Y p g.second o) = 𝟘 :=
  ff_buffer_arms_orthogonal p g.first.node g.first.arity g.first.inlet g.secondIn
    (fun h => g.inIn (congrArg Child.idx h)) o o

theorem ff_paired_entry_two_independent_modes (p : N) (g : FFPairedLateralSite) :
    ffPairedEntry p g (Y p g.first o) = X p g.first o ∧
    ffPairedEntry p g (Y p g.second o) = X p g.second o ∧
    B p (X p g.first o) (X p g.first o) = 𝟙 ∧
    B p (X p g.second o) (X p g.second o) = 𝟙 ∧
    B p (X p g.first o) (X p g.second o) = 𝟘 := by
  have hi := ff_paired_in_orthogonal p g
  have hi' := (omegaHaarCompletion_pair_comm p (Y p g.second o) (Y p g.first o)).trans hi
  refine ⟨?_,?_,(ff_buffer_arm_gram p g.first.node g.first.arity g.first.out).1 o,
    (ff_buffer_arm_gram p g.second.node g.second.arity g.second.out).1 o,ff_paired_out_orthogonal p g⟩
  · unfold ffPairedEntry
    rw [ff_paired_lateral_entry,hi',show B p (Y p g.first o) (Y p g.first o) = 𝟙 from
      (ff_buffer_arm_gram p g.first.node g.first.arity g.first.inlet).1 o,
      omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  · unfold ffPairedEntry
    rw [ff_paired_lateral_entry,hi,show B p (Y p g.second o) (Y p g.second o) = 𝟙 from
      (ff_buffer_arm_gram p g.second.node g.second.arity g.second.inlet).1 o,
      omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem ff_paired_entry_complex_linear (p : N) (g : FFPairedLateralSite) (x : H p) :
    ffPairedEntry p g (ffPairedQuarter p (Y p g.first o) (Y p g.second o) x) =
      ffPairedQuarter p (X p g.first o) (X p g.second o) (ffPairedEntry p g x) := by
  have hi := ff_paired_quarter_coordinates p (Y p g.first o) (Y p g.second o) x
    ((ff_buffer_arm_gram p g.first.node g.first.arity g.first.inlet).1 o)
    ((ff_buffer_arm_gram p g.second.node g.second.arity g.second.inlet).1 o)
    (ff_paired_in_orthogonal p g)
  have ho := ff_paired_linear_coordinates p (X p g.first o) (X p g.second o)
    ((ff_buffer_arm_gram p g.first.node g.first.arity g.first.out).1 o)
    ((ff_buffer_arm_gram p g.second.node g.second.arity g.second.out).1 o)
    (ff_paired_out_orthogonal p g) (B p (Y p g.first o) x) (B p (Y p g.second o) x)
  unfold ffPairedEntry
  rw [ff_paired_lateral_entry,hi.1,hi.2,ff_paired_lateral_entry]
  unfold ffPairedQuarter
  rw [ho.1,ho.2,omegaHaarCompletion_add_comm]

private theorem ff_paired_out2_fixed (p : N) (g : FFPairedLateralSite) (j : TreeN) :
    L p g.first false (X p g.second j) = X p g.second j := by
  have hf := ff_buffer_read_same p g.first.node g.first.arity g.secondOut j
  change P p (ffBufferRead g.first.node g.first.arity g.secondOut) (X p g.second j) = X p g.second j at hf
  conv => lhs; arg 4; rw [← hf]
  exact (ff_lateral_other_cut_fixed p g.first false g.secondOut (Ne.symm g.outOut) (Ne.symm g.inOut) _).trans hf

private theorem ff_paired_out1_fixed (p : N) (g : FFPairedLateralSite) (j : TreeN) :
    L p g.second false (X p g.first j) = X p g.first j := by
  have hf := ff_buffer_read_same p g.first.node g.first.arity g.first.out j
  change P p (ffBufferRead g.first.node g.first.arity g.first.out) (X p g.first j) = X p g.first j at hf
  conv => lhs; arg 4; rw [← hf]
  exact (ff_lateral_other_cut_fixed p g.second false g.first.out g.outOut g.outIn _).trans hf

theorem ff_paired_step_synchronous (p : N) (g : FFPairedLateralSite) (j : TreeN) :
    ffPairedLateralStep p g (Y p g.first o) = X p g.first o ∧
    ffPairedLateralStep p g (Y p g.second o) = X p g.second o ∧
    ffPairedLateralStep p g (X p g.first j) = X p g.first (TreeN.succ j) ∧
    ffPairedLateralStep p g (X p g.second j) = X p g.second (TreeN.succ j) := by
  unfold ffPairedLateralStep
  exact ⟨(congrArg (L p g.second false) (ff_lateral_limit_arrows p g.first j).1).trans
      (ff_paired_out1_fixed p g o),
    (congrArg (L p g.second false) (ff_paired_in2_fixed p g false o)).trans
      (ff_lateral_limit_arrows p g.second j).1,
    (congrArg (L p g.second false) (ff_lateral_limit_arrows p g.first j).2.1).trans
      (ff_paired_out1_fixed p g (TreeN.succ j)),
    (congrArg (L p g.second false) (ff_paired_out2_fixed p g j)).trans
      (ff_lateral_limit_arrows p g.second j).2.1⟩

private theorem ff_paired_step_sum_scale (p : N) (g : FFPairedLateralSite) (a b : TreeR QStar) (x y : H p) :
    ffPairedLateralStep p g (A p (S p a x) (S p b y)) =
      A p (S p a (ffPairedLateralStep p g x)) (S p b (ffPairedLateralStep p g y)) := by
  unfold ffPairedLateralStep
  rw [ff_lateral_limit_add,ff_lateral_limit_add,ff_lateral_limit_scale,ff_lateral_limit_scale,
    ff_lateral_limit_scale,ff_lateral_limit_scale]

theorem ff_paired_lateral_retained_coefficients (p : N) (g : FFPairedLateralSite) (a b : TreeR QStar)
    (j : TreeN) :
    cnnaMemory_iter p (ffPairedLateralStep p g) (TreeN.succ j)
      (A p (S p a (Y p g.first o)) (S p b (Y p g.second o))) =
    A p (S p a (X p g.first j)) (S p b (X p g.second j)) := by
  induction j with
  | nil =>
    change ffPairedLateralStep p g (A p (S p a (Y p g.first o)) (S p b (Y p g.second o))) = _
    rw [ff_paired_step_sum_scale,(ff_paired_step_synchronous p g o).1,(ff_paired_step_synchronous p g o).2.1]
    rfl
  | cons h j ih =>
    cases h
    change ffPairedLateralStep p g (cnnaMemory_iter p (ffPairedLateralStep p g) (TreeN.succ j)
      (A p (S p a (Y p g.first o)) (S p b (Y p g.second o)))) = _
    rw [ih,ff_paired_step_sum_scale,(ff_paired_step_synchronous p g j).2.2.1,
      (ff_paired_step_synchronous p g j).2.2.2]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_lateral_limit_adjoint
#print axioms LocalStar.Rootless.ff_lateral_other_cut_fixed
#print axioms LocalStar.Rootless.ff_lateral_other_cut_unchanged
#print axioms LocalStar.Rootless.ff_paired_cut_idem
#print axioms LocalStar.Rootless.ff_paired_lateral_entry
#print axioms LocalStar.Rootless.ff_paired_quarter_square
#print axioms LocalStar.Rootless.ff_paired_entry_two_independent_modes
#print axioms LocalStar.Rootless.ff_paired_entry_complex_linear
#print axioms LocalStar.Rootless.ff_paired_step_synchronous
#print axioms LocalStar.Rootless.ff_paired_lateral_retained_coefficients
