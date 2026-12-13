import Phase3_0150.JointResponseFiniteRanks
import Phase3_0150.JointResponseInfiniteDefect

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "sc" => omegaHaarCompletion_scale
local notation "ad" => omegaHaarCompletion_add
local notation "EV" => r181ResponseEval
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "sib" => (fun z : TreeZ => omegaStep TreeN.zero (OmegaNode.spine z) TreeN.one)
local notation "c₀" => (fun b : TreeN => (Child.first (TreeN.zero_lt_succ (TreeN.succ b)) : Child (r248Arity b)))

def p3jbBlock (p : N) (a : OmegaHaarAnchorIndex) (j : P3jrIndex a.b) : H p :=
  omegaHaarCompletion_rebase a.root p (r249Eval a.root a.b j.tail j.head)

def p3jbFromRoot (p : N) (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) :
    R248Word a.b → R181ResponseExpr
  | [] => p3jrFromRoot p a c []
  | d::w => .sum (p3jrFromRoot p a c (d::w))
      (.scale (-(TreeR.ofQ (inv (r249P a.b)))) (p3jrFromRoot p a d w))

theorem p3jb_from_root_eval (p : N) (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b))
    (w : R248Word a.b) (v : H p) :
    EV p (p3jbFromRoot p a c w) v = p3jrDyad p (p3jbBlock p a ⟨c,w⟩) (p3jrEta p a (p3jrRoot a.b)) v := by
  cases w with
  | nil =>
    change EV p (p3jrFromRoot p a c []) v = _
    rw [p3jr_from_root_eval]
    unfold p3jrEta p3jbBlock p3cxEtaAt
    rw [p3cw_eta_root]
  | cons d w =>
    let t := TreeR.ofQ (inv (r249P a.b))
    change ad p (EV p (p3jrFromRoot p a c (d::w)) v) (sc p (-t) (EV p (p3jrFromRoot p a d w) v)) = _
    rw [p3jr_from_root_eval,p3jr_from_root_eval]
    have he : p3jrEta p a ⟨c,d::w⟩ = ad p (sc p t (p3jrEta p a ⟨d,w⟩)) (p3jbBlock p a ⟨c,d::w⟩) := by
      unfold p3jrEta p3cxEtaAt p3jbBlock
      rw [r249_eta_cons,omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale]
    rw [he]
    apply omegaHaarCompletion_pair_ext p
    intro x
    unfold p3jrDyad
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    let r := ip p (p3jrEta p a (p3jrRoot a.b)) v
    let k := ip p x (p3jrEta p a ⟨d,w⟩)
    let e := ip p x (p3jbBlock p a ⟨c,d::w⟩)
    change r*(t*k+e) + (-t)*(r*k) = r*e
    rw [left_distrib,← mul_assoc r t k,← mul_assoc (-t) r k,neg_mul,mul_comm t r,neg_mul,
      add_right_comm,add_neg_cancel,zero_add]

def p3jbBlockDyad (p : N) (a : OmegaHaarAnchorIndex) (i j : P3jrIndex a.b) : R181ResponseExpr :=
  .product (p3jbFromRoot p a i.head i.tail) (r181ResponseStar (p3jbFromRoot p a j.head j.tail))

theorem p3jb_block_dyad (p : N) (a : OmegaHaarAnchorIndex) (i j : P3jrIndex a.b) (v : H p) :
    EV p (p3jbBlockDyad p a i j) v = p3jrDyad p (p3jbBlock p a i) (p3jbBlock p a j) v := by
  change EV p (p3jbFromRoot p a i.head i.tail) (EV p (r181ResponseStar (p3jbFromRoot p a j.head j.tail)) v) = _
  rw [p3jr_star_dyad p _ _ _ (p3jb_from_root_eval _ _ _ _) v,p3jb_from_root_eval]
  unfold p3jrDyad
  rw [omegaHaarCompletion_pair_scale_right]
  have he : ip p (p3jrEta p a (p3jrRoot a.b)) (p3jrEta p a (p3jrRoot a.b)) = 𝟙 :=
    p3cx_eta_at_root_unit p a (c₀ a.b)
  rw [he,mul_one]

def p3jbMatrixUnit (p : N) (z : TreeZ) (b n m : TreeN) : R181ResponseExpr :=
  p3jbBlockDyad p (A (sib z) b) ⟨c₀ b,p3jdSpineWord b n⟩ ⟨c₀ b,p3jdSpineWord b m⟩

theorem p3jb_actual_matrix_unit (p : N) (z : TreeZ) (b n m : TreeN) (v : H p) :
    EV p (p3jbMatrixUnit p z b n m) v = p3jrDyad p (p3jdDefectVector p z b n) (p3jdDefectVector p z b m) v :=
  p3jb_block_dyad p _ _ _ v

theorem p3jb_matrix_multiplication (p : N) (z : TreeZ) (b i j k l : TreeN) (v : H p) :
    EV p (.product (p3jbMatrixUnit p z b i j) (p3jbMatrixUnit p z b k l)) v =
      if j=k then EV p (p3jbMatrixUnit p z b i l) v else Z p := by
  change EV p (p3jbMatrixUnit p z b i j) (EV p (p3jbMatrixUnit p z b k l) v) = _
  rw [p3jb_actual_matrix_unit p z b k l,p3jb_actual_matrix_unit p z b i j]
  unfold p3jrDyad
  rw [omegaHaarCompletion_pair_scale_right]
  by_cases h : j=k
  · rw [ite_eq_left h,h,p3jd_defect_unit,mul_one,p3jb_actual_matrix_unit]
    rfl
  · rw [ite_eq_right h,p3jd_defect_orthogonal _ _ _ _ _ h,mul_zero,omegaHaarCompletion_scale_zero]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3jb_from_root_eval
#print axioms LocalStar.Rootless.p3jb_block_dyad
#print axioms LocalStar.Rootless.p3jb_actual_matrix_unit
#print axioms LocalStar.Rootless.p3jb_matrix_multiplication
