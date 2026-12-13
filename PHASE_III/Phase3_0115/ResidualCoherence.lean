import Phase3_0115.RegionalCoherence
import Phase3_0112.ResidualProjectors

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "ev" => r181ResponseEval g
local notation "cls" => r181AlgebraClass g

def cnna113SwapExpr (A D M : R181ResponseExpr) (u v : TreeR QStar) : R181ResponseExpr :=
  .scale u (.sum (.scale v (.product D (.product M A))) (.scale v (.product A (.product M D))))

theorem cnna113_swap_expr_eval (A D M : R181ResponseExpr) (a b m y : H) (u v : TreeR QStar)
    (hA : ∀ x, ev A x = S (B a x) a) (hD : ∀ x, ev D x = S (B b x) b)
    (hM : ∀ x, ev M x = S (B m x) m) (hv : v * (B b m * B m a) = 𝟙) :
    ev (cnna113SwapExpr A D M u v) y =
      S u (omegaHaarCompletion_add g (r184Outer g b a y) (r184Outer g a b y)) := by
  have hv' : v * (B a m * B m b) = 𝟙 := by
    rw [omegaHaarCompletion_pair_comm g a m, omegaHaarCompletion_pair_comm g m b,
      mul_comm (B m a) (B b m), hv]
  change S u (omegaHaarCompletion_add g
    (ev (.scale v (.product D (.product M A))) y)
    (ev (.scale v (.product A (.product M D))) y)) = _
  rw [cnna111_cross_rank_actual g A D M a b m v hA hD hM hv y,
    cnna111_cross_rank_actual g D A M b a m v hD hA hM hv' y]

theorem cnna113_swap_expr_actions (A D M : R181ResponseExpr) (a b m : H) (u v : TreeR QStar)
    (hA : ∀ x, ev A x = S (B a x) a) (hD : ∀ x, ev D x = S (B b x) b)
    (hM : ∀ x, ev M x = S (B m x) m) (hv : v * (B b m * B m a) = 𝟙)
    (hu : u * B a a = 𝟙) (he : B b b = B a a) (hab : B a b = 𝟘) :
    ev (cnna113SwapExpr A D M u v) a = b ∧ ev (cnna113SwapExpr A D M u v) b = a := by
  have hba : B b a = 𝟘 := (omegaHaarCompletion_pair_comm g b a).trans hab
  constructor
  · rw [cnna113_swap_expr_eval g A D M a b m a u v hA hD hM hv]
    unfold r184Outer
    rw [hba,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
      omegaHaarCompletion_scale_mul,hu,omegaHaarCompletion_scale_one]
  · rw [cnna113_swap_expr_eval g A D M a b m b u v hA hD hM hv]
    unfold r184Outer
    rw [hab,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,
      omegaHaarCompletion_scale_mul,he,hu,omegaHaarCompletion_scale_one]

theorem cnna113_swap_expr_symmetric (A D M : R181ResponseExpr) (a b m y z : H) (u v : TreeR QStar)
    (hA : ∀ x, ev A x = S (B a x) a) (hD : ∀ x, ev D x = S (B b x) b)
    (hM : ∀ x, ev M x = S (B m x) m) (hv : v * (B b m * B m a) = 𝟙) :
    B (ev (cnna113SwapExpr A D M u v) y) z = B y (ev (cnna113SwapExpr A D M u v) z) := by
  rw [cnna113_swap_expr_eval g A D M a b m y u v hA hD hM hv,
    cnna113_swap_expr_eval g A D M a b m z u v hA hD hM hv,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    r184Outer_adjoint,r184Outer_adjoint,add_comm]

def cnna113ResidualAt (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (c : Child (r248Arity b)) : H :=
  omegaHaarCompletion_rebase o g (omegaHaarCompletion_difference o (r249Profile o b d h [c])
    (omegaHaarCompletion_reminimize o (r249Base o b) (r249Profile o b d h [c])))

theorem cnna113_residual_at_rank (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (c : Child (r248Arity b)) (y : H) :
    let a := cnna113ResidualAt g o b d h c
    ev (cnna111ResidualLineExpr o b d c) y = S (B a y) a := by
  dsimp only
  let x := omegaHaarCompletion_rebase g o y
  have hx : omegaHaarCompletion_rebase o g x = y := by
    dsimp only [x]
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
  have hw := congrArg (omegaHaarCompletion_rebase o g) (cnna111_residual_line_actual o b d h c x)
  rw [r182ResponseEval_rebase,hx,omegaHaarCompletion_rebase_scale] at hw
  have hp := r252_rebase_pair o g
    (omegaHaarCompletion_difference o (r249Profile o b d h [c])
      (omegaHaarCompletion_reminimize o (r249Base o b) (r249Profile o b d h [c]))) x
  rw [hx] at hp
  rw [← hp] at hw
  exact hw

theorem cnna113_residual_at_norm (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (c : Child (r248Arity b)) :
    let a := cnna113ResidualAt g o b d h c
    B a a = TreeR.ofQ (cnna111ResidualNormQ b d) := by
  dsimp only [cnna113ResidualAt]
  rw [r252_rebase_pair]
  exact cnna111_residual_norm_actual o b d h c

theorem cnna113_residual_at_fixed (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (c : Child (r248Arity b)) :
    P ⟨o,d⟩ (cnna113ResidualAt g o b d h c) = cnna113ResidualAt g o b d h c := by
  have hp : OmegaHaarAnchorLE (r249Base o b) ⟨o,d⟩ := ⟨h,OmegaSelectedWordReach.origin⟩
  have hq : OmegaHaarAnchorLE (r249Deep o b d [c]) ⟨o,d⟩ := by
    refine ⟨TreeN.le_refl _, ?_⟩
    exact OmegaSelectedWordReach.next o OmegaSelectedWordReach.origin (omegaHaarStageChildIncl b d h c)
  unfold cnna113ResidualAt
  rw [← omegaHaarCompletion_reminimize_rebase]
  rw [cnna111_local_residual_fixed o _ _ _ hp hq _ (r249_profile_fixed o b d h [c])]

theorem cnna113_aligned_residual_pair (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (c e : Child (r248Arity b)) (t : R248Word b) :
    let r := omegaSelectedWordNode TreeN.zero o (appL t [c])
    omegaHaarCompletion_pair o (cnna113ResidualAt o o b d h c) (cnna113ResidualAt o r b d h e) =
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth (e :: t)) * cnna111ResidualNormQ b d) := by
  dsimp only
  let r := omegaSelectedWordNode TreeN.zero o (appL t [c])
  have he := cnna111_aligned_child_path o b d h c e t
  dsimp only at he
  unfold cnna113ResidualAt
  rw [omegaHaarCompletion_rebase_id,omegaHaarCompletion_rebase_difference,
    omegaHaarCompletion_reminimize_rebase]
  have hr : omegaHaarCompletion_rebase r o (r249Profile r b d h [e]) =
      r249Profile o b d h (appL (e :: t) [c]) := by
    exact cnna108_profile_rebase r b d h o (omegaSelectedWordNode TreeN.zero r [e])
  rw [hr,he.1,cnna111_residual_norm_actual o b d h c,TreeR.ofQ_mul]

private theorem invCast_mul (q : QStar) (hq : q ≠ 𝟘) :
    TreeR.ofQ (inv q) * TreeR.ofQ q = 𝟙 := by
  rw [← TreeR.ofQ_mul, (inv_mul_cancel' hq : inv q * q = 𝟙),TreeR.ofQ_one]

theorem cnna113_residual_split_and_probe (o x y : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLT b d) (i j c : Child (r248Arity b))
    (hxy : r185AnchorDisjoint ⟨x,d⟩ ⟨y,d⟩) (w : QStar) (hw : w ≠ 𝟘)
    (letA : let a := cnna113ResidualAt g x b d (TreeN.le_of_lt h) i
            let m := cnna113ResidualAt g o b d (TreeN.le_of_lt h) c
            B m a = TreeR.ofQ w)
    (letB : let v := cnna113ResidualAt g y b d (TreeN.le_of_lt h) j
            let m := cnna113ResidualAt g o b d (TreeN.le_of_lt h) c
            B v m = TreeR.ofQ w) :
    let a := cnna113ResidualAt g x b d (TreeN.le_of_lt h) i
    let v := cnna113ResidualAt g y b d (TreeN.le_of_lt h) j
    let q := cnna111ResidualNormQ b d
    let k := TreeR.ofQ (inv (q+q))
    let J := cls (cnna113SwapExpr (cnna111ResidualLineExpr x b d i) (cnna111ResidualLineExpr y b d j)
      (cnna111ResidualLineExpr o b d c) (TreeR.ofQ (inv q)) (TreeR.ofQ (inv (w*w))))
    cnna113RegionalRestriction g (fun z => r185ConeRegion ⟨x,d⟩ z ∨ r185ConeRegion ⟨y,d⟩ z)
      (cnna113CoherentRead g a v k) =
        cnna113RegionalRestriction g (fun z => r185ConeRegion ⟨x,d⟩ z ∨ r185ConeRegion ⟨y,d⟩ z)
          (cnna113MixtureRead g a v k) ∧
      cnna113CoherentRead g a v k J = 𝟙 ∧ cnna113MixtureRead g a v k J = 𝟘 := by
  dsimp only
  let l := TreeN.le_of_lt h
  let a := cnna113ResidualAt g x b d l i
  let v := cnna113ResidualAt g y b d l j
  let m := cnna113ResidualAt g o b d l c
  let q := cnna111ResidualNormQ b d
  have ha := cnna113_residual_at_fixed g x b d l i
  have hb := cnna113_residual_at_fixed g y b d l j
  have h0 := cnna111_disjoint_fixed_pair g ⟨x,d⟩ ⟨y,d⟩ hxy a v ha hb
  have hqa : B a a = TreeR.ofQ q := cnna113_residual_at_norm g x b d l i
  have hqb : B v v = TreeR.ofQ q := cnna113_residual_at_norm g y b d l j
  have hq := cnna111_residual_norm_nonzero b d h
  have hp : (𝟘 : TreeR QStar) < TreeR.ofQ q := by
    unfold q cnna111ResidualNormQ
    rw [TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul,TreeR.ofQ_mul]
    exact cnna108_residual_scale_pos b d h TreeN.one
  have hs : q+q ≠ 𝟘 := by
    intro hz
    have Hpos := TreeR.add_lt_add_right (TreeR.ofQ q) hp
    rw [zero_add,← TreeR.ofQ_add,hz,TreeR.ofQ_zero] at Hpos
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hp Hpos)
  have hk : TreeR.ofQ (inv (q+q)) * (B a a + B v v) = 𝟙 := by
    rw [hqa,hqb,← TreeR.ofQ_add]
    exact invCast_mul (q+q) hs
  have hu : TreeR.ofQ (inv q) * B a a = 𝟙 := by rw [hqa,invCast_mul q hq]
  have hv : TreeR.ofQ (inv (w*w)) * (B v m * B m a) = 𝟙 := by
    change B m a = TreeR.ofQ w at letA
    change B v m = TreeR.ofQ w at letB
    rw [letA,letB,← TreeR.ofQ_mul]
    exact invCast_mul (w*w) (fun hz => mul_ne_zero' hw hw hz)
  have he := cnna113_swap_expr_actions g _ _ _ a v m _ _ (cnna113_residual_at_rank g x b d l i)
    (cnna113_residual_at_rank g y b d l j) (cnna113_residual_at_rank g o b d l c)
    hv hu (hqb.trans hqa.symm) h0
  exact ⟨cnna113_split_restriction g ⟨x,d⟩ ⟨y,d⟩ hxy a v ha hb _,cnna113_swap_reads g a v _ _ hk h0 he.1 he.2⟩

theorem cnna113_aligned_sibling_states (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLT b d) (c i j e : Child (r248Arity b)) (t : R248Word b) (hn : i.idx ≠ j.idx) :
    let x := omegaSelectedWordNode TreeN.zero o (i :: appL t [c])
    let y := omegaSelectedWordNode TreeN.zero o (j :: appL t [c])
    let a := cnna113ResidualAt o x b d (TreeN.le_of_lt h) e
    let v := cnna113ResidualAt o y b d (TreeN.le_of_lt h) e
    let q := cnna111ResidualNormQ b d
    let w := omegaNoteDecay (TreeN.succ b) (Word.depth (e :: i :: t)) * q
    let k := TreeR.ofQ (inv (q+q))
    let J := r181AlgebraClass o (cnna113SwapExpr (cnna111ResidualLineExpr x b d e) (cnna111ResidualLineExpr y b d e)
      (cnna111ResidualLineExpr o b d c) (TreeR.ofQ (inv q)) (TreeR.ofQ (inv (w*w))))
    cnna113RegionalRestriction o (fun z => r185ConeRegion ⟨x,d⟩ z ∨ r185ConeRegion ⟨y,d⟩ z)
      (cnna113CoherentRead o a v k) =
        cnna113RegionalRestriction o (fun z => r185ConeRegion ⟨x,d⟩ z ∨ r185ConeRegion ⟨y,d⟩ z)
          (cnna113MixtureRead o a v k) ∧
      cnna113CoherentRead o a v k J = 𝟙 ∧ cnna113MixtureRead o a v k J = 𝟘 := by
  dsimp only
  have ha := cnna113_aligned_residual_pair o b d (TreeN.le_of_lt h) c e (i::t)
  have hb := cnna113_aligned_residual_pair o b d (TreeN.le_of_lt h) c e (j::t)
  refine cnna113_residual_split_and_probe o o _ _ b d h e e c
    (cnna111_aligned_sibling_disjoint o b d c i j t hn) _
    (fun hz => mul_ne_zero' (omegaNoteDecay_ne_zero _ _) (cnna111_residual_norm_nonzero b d h) hz) ha ?_
  dsimp only at hb ⊢
  rw [omegaHaarCompletion_pair_comm]
  exact hb

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnna113SwapExpr
#print axioms LocalStar.Rootless.cnna113_swap_expr_eval
#print axioms LocalStar.Rootless.cnna113_swap_expr_actions
#print axioms LocalStar.Rootless.cnna113_swap_expr_symmetric
#print axioms LocalStar.Rootless.cnna113ResidualAt
#print axioms LocalStar.Rootless.cnna113_residual_at_rank
#print axioms LocalStar.Rootless.cnna113_residual_at_norm
#print axioms LocalStar.Rootless.cnna113_residual_at_fixed
#print axioms LocalStar.Rootless.cnna113_residual_split_and_probe

#print axioms LocalStar.Rootless.cnna113_aligned_residual_pair
#print axioms LocalStar.Rootless.cnna113_aligned_sibling_states
