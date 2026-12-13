import Phase3_0115.ResidualCoherence
import Phase3_0112.GeneratedWord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "D" => omegaHaarCompletion_difference g
local notation "plus" => omegaHaarCompletion_add g
local notation "ev" => r181ResponseEval g
local notation "two" => omegaRealTwo

def cnnaEscapeAxis (A J : R181ResponseExpr) (r : TreeR QStar) : R181ResponseExpr :=
  let F : R181ResponseExpr := .sum .unit (.scale (-𝟙) J)
  .scale r (.product F (.product A (r181ResponseStar F)))

def cnnaEscapeSwap (A J : R181ResponseExpr) (r : TreeR QStar) : R181ResponseExpr :=
  .scale (-𝟙) (p3djGeneratedReflectionExpr (cnnaEscapeAxis A J r))

theorem cnna_escape_axis_rank (A J : R181ResponseExpr) (a b : H) (r : TreeR QStar)
    (hA : ∀ x, ev A x = S (B a x) a) (hJ : ev J a = b) (x : H) :
    ev (cnnaEscapeAxis A J r) x = S (r * B (D a b) x) (D a b) := by
  let F : R181ResponseExpr := .sum .unit (.scale (-𝟙) J)
  have he : ev F a = D a b := by
    change plus a (S (-𝟙) (ev J a)) = _
    rw [hJ,r184Scale_minusOne]
    rfl
  have hh := cnna111_bridge_sandwich g A F a hA x
  rw [he] at hh
  change S r (ev (.product F (.product A (r181ResponseStar F))) x) = _
  rw [hh,omegaHaarCompletion_scale_mul]

theorem cnna_escape_swap_exact (A J : R181ResponseExpr) (a b : H) (r : TreeR QStar)
    (hA : ∀ x, ev A x = S (B a x) a) (hJ : ev J a = b)
    (hab : B a b = 𝟘) (he : B b b = B a a) (hn : r * (B a a + B a a) = 𝟙) :
    let T := ev (cnnaEscapeSwap A J r)
    (∀ x y, B (T x) (T y) = B x y) ∧ T a = b ∧ T b = a ∧
      (∀ x, B a x = 𝟘 → B b x = 𝟘 → T x = x) := by
  dsimp only
  let X := cnnaEscapeAxis A J r
  let T := cnnaEscapeSwap A J r
  let v := D a b
  have hr := cnna_escape_axis_rank g A J a b r hA hJ
  have hba : B b a = 𝟘 := (omegaHaarCompletion_pair_comm g b a).trans hab
  have hva : B v a = B a a := by
    unfold v
    rw [omegaHaarCompletion_pair_difference_left,hba,neg_zero,add_zero]
  have hvb : B v b = -B a a := by
    unfold v
    rw [omegaHaarCompletion_pair_difference_left,hab,he,zero_add]
  have hv : B v v = B a a + B a a := by
    change B v (D a b) = _
    rw [omegaHaarCompletion_pair_difference_right,hva,hvb,neg_neg]
  have hc : two * (r*B a a) = 𝟙 := by
    rw [omegaRealTwo_mul_eq_add,← left_distrib,hn]
  have hp : ∀ x y, B (ev T x) y = B x y + -(two*(r*B v x)*B v y) := by
    intro x y
    change B (S (-𝟙) (ev (p3djGeneratedReflectionExpr X) x)) y = _
    rw [r184Scale_minusOne,omegaHaarCompletion_pair_neg_left]
    change -(B (plus (S two (ev X x)) (S (-𝟙) x)) y) = _
    rw [hr x,omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
      neg_mul,one_mul,neg_add,neg_neg,add_comm]
  refine ⟨?_,?_,?_,?_⟩
  · have hf : ev X v = v := by rw [hr v,hv,hn,omegaHaarCompletion_scale_one]
    intro x y
    change B (S (-𝟙) (ev (p3djGeneratedReflectionExpr X) x))
      (S (-𝟙) (ev (p3djGeneratedReflectionExpr X) y)) = _
    rw [r184Scale_minusOne,r184Scale_minusOne,omegaHaarCompletion_pair_neg_left,
      omegaHaarCompletion_pair_neg_right,neg_neg]
    exact p3dj_generated_reflection_pair g X (p3dj_rank_selfAdjoint g X v r hr)
      (p3dj_rank_idem g X v r hr hf) x y
  · apply omegaHaarCompletion_pair_ext g
    intro y
    rw [omegaHaarCompletion_pair_comm g y (ev T a),hp,hva,hc,one_mul]
    change B a y + -B (D a b) y = B y b
    rw [omegaHaarCompletion_pair_difference_left,neg_add,neg_neg,
      ← add_assoc,add_neg_cancel,zero_add,omegaHaarCompletion_pair_comm]
  · apply omegaHaarCompletion_pair_ext g
    intro y
    rw [omegaHaarCompletion_pair_comm g y (ev T b),hp,hvb,mul_neg,mul_neg,hc,neg_mul,one_mul,neg_neg]
    change B b y + B (D a b) y = B y a
    rw [omegaHaarCompletion_pair_difference_left,add_comm (B a y),← add_assoc,add_neg_cancel,zero_add,
      omegaHaarCompletion_pair_comm]
  · intro x ha hb
    have hz : B v x = 𝟘 := by unfold v; rw [omegaHaarCompletion_pair_difference_left,ha,hb,neg_zero,add_zero]
    apply omegaHaarCompletion_pair_ext g
    intro y
    rw [omegaHaarCompletion_pair_comm g y (ev T x),hp,hz,mul_zero,mul_zero,zero_mul,neg_zero,add_zero,
      omegaHaarCompletion_pair_comm]

end

open Energy FTree Ground

def cnnaEscapeRoot (o : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (t : R248Word b) : OmegaNode TreeN.zero :=
  omegaSelectedWordNode TreeN.zero o (appL t [c])

def cnnaEscapeNorm (b d : TreeN) : QStar := cnna111ResidualNormQ b d

def cnnaEscapeOverlap (b d : TreeN) (e : Child (r248Arity b)) (t : R248Word b) : QStar :=
  omegaNoteDecay (TreeN.succ b) (Word.depth (e::t)) * cnnaEscapeNorm b d

def cnnaEscapeStep (o : OmegaNode TreeN.zero) (b d : TreeN)
    (c e : Child (r248Arity b)) (t s : R248Word b) : R181ResponseExpr :=
  let A := cnna111ResidualLineExpr (cnnaEscapeRoot o b c t) b d e
  let L := cnna111ResidualLineExpr (cnnaEscapeRoot o b c s) b d e
  let M := cnna111ResidualLineExpr o b d c
  let q := cnnaEscapeNorm b d
  let J := cnna113SwapExpr A L M (TreeR.ofQ (inv q))
    (TreeR.ofQ (inv (cnnaEscapeOverlap b d e s * cnnaEscapeOverlap b d e t)))
  cnnaEscapeSwap A J (TreeR.ofQ (inv (q+q)))

theorem cnna_escape_step_actual (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLT b d) (c e : Child (r248Arity b)) (t s : R248Word b)
    (hts : r185AnchorDisjoint ⟨cnnaEscapeRoot o b c t,d⟩ ⟨cnnaEscapeRoot o b c s,d⟩) :
    let a := cnna113ResidualAt o (cnnaEscapeRoot o b c t) b d (TreeN.le_of_lt h) e
    let v := cnna113ResidualAt o (cnnaEscapeRoot o b c s) b d (TreeN.le_of_lt h) e
    let T := r181ResponseEval o (cnnaEscapeStep o b d c e t s)
    let B := omegaHaarCompletion_pair o
    (∀ x y, B (T x) (T y) = B x y) ∧ T a = v ∧ T v = a ∧
      (∀ x, B a x = 𝟘 → B v x = 𝟘 → T x = x) := by
  dsimp only
  let l := TreeN.le_of_lt h
  let x := cnnaEscapeRoot o b c t
  let y := cnnaEscapeRoot o b c s
  let a := cnna113ResidualAt o x b d l e
  let v := cnna113ResidualAt o y b d l e
  let m := cnna113ResidualAt o o b d l c
  let q := cnnaEscapeNorm b d
  let wt := cnnaEscapeOverlap b d e t
  let ws := cnnaEscapeOverlap b d e s
  let A := cnna111ResidualLineExpr x b d e
  let L := cnna111ResidualLineExpr y b d e
  let M := cnna111ResidualLineExpr o b d c
  let B := omegaHaarCompletion_pair o
  have hna : B a a = TreeR.ofQ q := cnna113_residual_at_norm o x b d l e
  have hnb : B v v = TreeR.ofQ q := cnna113_residual_at_norm o y b d l e
  have hab := cnna111_disjoint_fixed_pair o ⟨x,d⟩ ⟨y,d⟩ hts a v
    (cnna113_residual_at_fixed o x b d l e) (cnna113_residual_at_fixed o y b d l e)
  have hq : q ≠ 𝟘 := cnna111_residual_norm_nonzero b d h
  have hwt : wt ≠ 𝟘 := fun hz => mul_ne_zero' (omegaNoteDecay_ne_zero _ _) hq hz
  have hws : ws ≠ 𝟘 := fun hz => mul_ne_zero' (omegaNoteDecay_ne_zero _ _) hq hz
  have hma : B m a = TreeR.ofQ wt := cnna113_aligned_residual_pair o b d l c e t
  have hvm : B v m = TreeR.ofQ ws := by
    change omegaHaarCompletion_pair o v m = _
    rw [omegaHaarCompletion_pair_comm]
    exact cnna113_aligned_residual_pair o b d l c e s
  have hu : TreeR.ofQ (inv q)*B a a = 𝟙 := by
    rw [hna,← TreeR.ofQ_mul,inv_mul_cancel' hq,TreeR.ofQ_one]
  have hk : TreeR.ofQ (inv (ws*wt)) * (B v m * B m a) = 𝟙 := by
    rw [hma,hvm,← TreeR.ofQ_mul,← TreeR.ofQ_mul,inv_mul_cancel' (fun hz => mul_ne_zero' hws hwt hz),TreeR.ofQ_one]
  have hp : (𝟘 : TreeR QStar) < TreeR.ofQ q := by
    unfold q cnnaEscapeNorm cnna111ResidualNormQ
    rw [TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_mul,TreeR.ofQ_mul]
    exact cnna108_residual_scale_pos b d h TreeN.one
  have hqq : q+q ≠ 𝟘 := by
    intro hz
    have hpos := TreeR.add_lt_add_right (TreeR.ofQ q) hp
    rw [zero_add,← TreeR.ofQ_add,hz,TreeR.ofQ_zero] at hpos
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hp hpos)
  have hn : TreeR.ofQ (inv (q+q))*(B a a+B a a) = 𝟙 := by
    rw [hna,← TreeR.ofQ_add,← TreeR.ofQ_mul,inv_mul_cancel' hqq,TreeR.ofQ_one]
  have hA := cnna113_residual_at_rank o x b d l e
  have hJ := cnna113_swap_expr_actions o A L M a v m _ _ hA
    (cnna113_residual_at_rank o y b d l e) (cnna113_residual_at_rank o o b d l c)
    hk hu (hnb.trans hna.symm) hab
  exact cnna_escape_swap_exact o A _ a v _ hA hJ.1 hab (hnb.trans hna.symm) hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaEscapeAxis
#print axioms LocalStar.Rootless.cnnaEscapeSwap
#print axioms LocalStar.Rootless.cnna_escape_axis_rank
#print axioms LocalStar.Rootless.cnna_escape_swap_exact
#print axioms LocalStar.Rootless.cnnaEscapeRoot
#print axioms LocalStar.Rootless.cnnaEscapeNorm
#print axioms LocalStar.Rootless.cnnaEscapeOverlap
#print axioms LocalStar.Rootless.cnnaEscapeStep
#print axioms LocalStar.Rootless.cnna_escape_step_actual
