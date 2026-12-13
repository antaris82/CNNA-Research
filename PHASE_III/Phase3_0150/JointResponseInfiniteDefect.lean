import Phase3_0119.SelectionTransport
import Phase3_0112.ResidualCells

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "U" => p3selTransport (-TreeZ.oneZ)
local notation "B" => p3selTransport TreeZ.oneZ
local notation "s" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "sib" => (fun z : TreeZ => omegaStep TreeN.zero (s z) TreeN.one)
local notation "c₀" => (fun b : TreeN => (Child.first (TreeN.zero_lt_succ (TreeN.succ b)) : Child (r248Arity b)))

def p3jdSpineWord (b : TreeN) : TreeN → R248Word b
  | [] => []
  | _::n => c₀ b :: p3jdSpineWord b n

theorem p3jd_word_depth (b n : TreeN) : Word.depth (p3jdSpineWord b n) = n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change TreeN.succ (Word.depth (p3jdSpineWord b n)) = TreeN.succ n
    rw [ih]

def p3jdDefectVector (p : N) (z : TreeZ) (b n : TreeN) : H p :=
  omegaHaarCompletion_rebase (sib z) p (r249Eval (sib z) b (p3jdSpineWord b n) (c₀ b))

theorem p3jd_defect_unit (p : N) (z : TreeZ) (b n : TreeN) :
    ip p (p3jdDefectVector p z b n) (p3jdDefectVector p z b n) = 𝟙 := by
  unfold p3jdDefectVector
  rw [r252_rebase_pair,r249_eval_unit]

theorem p3jd_defect_orthogonal (p : N) (z : TreeZ) (b n m : TreeN) (hn : n ≠ m) :
    ip p (p3jdDefectVector p z b n) (p3jdDefectVector p z b m) = 𝟘 := by
  unfold p3jdDefectVector
  rw [r252_rebase_pair]
  apply r249_block_pair_distinct
  · exact r249_amp_balanced _ _
  · exact r249_amp_balanced _ _
  · intro h
    have hh := congrArg Word.depth h
    rw [p3jd_word_depth,p3jd_word_depth] at hh
    exact hn hh

theorem p3jd_sibling_fixes (p : N) (z : TreeZ) (b n : TreeN) :
    P p (A (sib z) b) (p3jdDefectVector p z b n) = p3jdDefectVector p z b n := by
  unfold p3jdDefectVector
  rw [← omegaHaarCompletion_reminimize_rebase,r249_eval_fixed]

theorem p3jd_parent_fixes (p : N) (z : TreeZ) (b n : TreeN) :
    P p (A (s z) b) (p3jdDefectVector p z b n) = p3jdDefectVector p z b n := by
  have hc : TreeN.PathLT TreeN.one (r248Arity b) :=
    TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)
  have he : OmegaHaarAnchorLE (A (sib z) b) (A (s z) b) :=
    ⟨TreeN.le_refl _,(omegaSelectedWordReach_step_iff _ _ _ _ .origin TreeN.one).mpr hc⟩
  let x := p3jdDefectVector p z b n
  exact (congrArg (P p (A (s z) b)) (p3jd_sibling_fixes p z b n).symm).trans
    ((omegaHaarCompletion_reminimize_nested_up p _ _ he x).trans (p3jd_sibling_fixes p z b n))

theorem p3jd_forward_child_dark (p : N) (z : TreeZ) (b n : TreeN) :
    P p (A (s (z+TreeZ.oneZ)) b) (p3jdDefectVector p z b n) = Z p := by
  let x := p3jdDefectVector p z b n
  have he : R251EdgeDisjoint (A (s (z+TreeZ.oneZ)) b) (A (sib z) b) :=
    cnna111_sibling_anchors_disjoint (s z) b TreeN.zero TreeN.one (fun h => nomatch h)
  exact (congrArg (P p (A (s (z+TreeZ.oneZ)) b)) (p3jd_sibling_fixes p z b n).symm).trans
    (omegaHaarCompletion_reminimize_disjoint_zero p _ _ x he)

theorem p3jd_defect_fixes (p : N) (z : TreeZ) (b n : TreeN) :
    D p (P p (A (s z) b) (p3jdDefectVector p z b n))
      (P p (A (s (z+TreeZ.oneZ)) b) (p3jdDefectVector p z b n)) = p3jdDefectVector p z b n := by
  rw [p3jd_parent_fixes,p3jd_forward_child_dark]
  apply omegaHaarCompletion_pair_ext p
  intro w
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3jd_transport_corner_projections (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    let C := fun y => U p (P p (A (s z) b) y)
    let T := fun y => P p (A (s z) b) (B p y)
    T (C x) = P p (A (s z) b) x ∧ C (T x) = P p (A (s (z+TreeZ.oneZ)) b) x := by
  dsimp only
  constructor
  · rw [p3sel_transport_right_inverse TreeZ.oneZ,omegaHaarCompletion_reminimize_idem]
  · have he := p3sel_transport_right_inverse (-TreeZ.oneZ) p x
    rw [neg_neg] at he
    rw [omegaHaarCompletion_reminimize_idem,p3sel_transport_covariant,he,neg_neg]
    rfl

theorem p3jd_transport_difference_exact (p : N) (z : TreeZ) (b n : TreeN) :
    let x := p3jdDefectVector p z b n
    D p (P p (A (s z) b) (U p (B p x))) (U p (P p (A (s z) b) (B p x))) = x := by
  let x := p3jdDefectVector p z b n
  have hU := p3sel_transport_right_inverse (-TreeZ.oneZ) p x
  rw [neg_neg] at hU
  change D p (P p (A (s z) b) (U p (B p x))) (U p (P p (A (s z) b) (B p x))) = x
  rw [p3sel_transport_covariant (-TreeZ.oneZ) p (A (s z) b),hU,neg_neg]
  exact p3jd_defect_fixes p z b n

theorem p3jd_transport_commutator (p : N) (z : TreeZ) (b : TreeN) (x : H p) :
    D p (P p (A (s z) b) (U p x)) (U p (P p (A (s z) b) x)) =
      D p (P p (A (s z) b) (U p x)) (P p (A (s (z+TreeZ.oneZ)) b) (U p x)) := by
  rw [p3sel_transport_covariant,neg_neg]
  rfl

theorem p3jd_transport_corner_adjoint (p : N) (z : TreeZ) (b : TreeN) (x y : H p) :
    ip p (U p (P p (A (s z) b) x)) y = ip p x (P p (A (s z) b) (B p y)) := by
  have he := p3sel_transport_right_inverse (-TreeZ.oneZ) p y
  rw [neg_neg] at he
  calc
    _ = ip p (U p (P p (A (s z) b) x)) (U p (B p y)) := congrArg _ he.symm
    _ = ip p (P p (A (s z) b) x) (B p y) := p3sel_transport_pair _ _ _ _
    _ = _ := omegaHaarCompletion_reminimize_selfAdjoint _ _ _ _

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3jd_word_depth
#print axioms LocalStar.Rootless.p3jd_defect_unit
#print axioms LocalStar.Rootless.p3jd_defect_orthogonal
#print axioms LocalStar.Rootless.p3jd_sibling_fixes
#print axioms LocalStar.Rootless.p3jd_parent_fixes
#print axioms LocalStar.Rootless.p3jd_forward_child_dark
#print axioms LocalStar.Rootless.p3jd_defect_fixes
#print axioms LocalStar.Rootless.p3jd_transport_corner_projections
#print axioms LocalStar.Rootless.p3jd_transport_difference_exact
#print axioms LocalStar.Rootless.p3jd_transport_commutator
#print axioms LocalStar.Rootless.p3jd_transport_corner_adjoint
