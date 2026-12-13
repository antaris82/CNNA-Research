import Phase3_0115.ResidualCoherence
import Phase3_0112.GeneratedWord

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "ev" => r181ResponseEval g
local notation "cls" => r181AlgebraClass g
local notation "plus" => omegaHaarCompletion_add g
local notation "two" => omegaRealTwo

def cnna113TiltedProjector (A J : R181ResponseExpr) (r : TreeR QStar) : R181ResponseExpr :=
  let F : R181ResponseExpr := .sum .unit (.scale omegaRealTwo J)
  .scale r (.product F (.product A (r181ResponseStar F)))

theorem cnna113_tilted_projector_rank (A J : R181ResponseExpr) (a b : H) (r : TreeR QStar)
    (hA : ∀ x, ev A x = S (B a x) a) (hJ : ev J a = b) (x : H) :
    let v := plus a (S two b)
    ev (cnna113TiltedProjector A J r) x = S (r * B v x) v := by
  dsimp only
  let F : R181ResponseExpr := .sum .unit (.scale two J)
  have he : ev F a = plus a (S two b) := by
    change plus a (S two (ev J a)) = _
    rw [hJ]
  have hh := cnna111_bridge_sandwich g A F a hA x
  rw [he] at hh
  change S r (ev (.product F (.product A (r181ResponseStar F))) x) = _
  rw [hh,omegaHaarCompletion_scale_mul]

theorem cnna113_tilted_reflection_readout (A J : R181ResponseExpr) (a b : H)
    (r : TreeR QStar) (hA : ∀ x, ev A x = S (B a x) a) (hJ : ev J a = b)
    (ab : B a b = 𝟘) (ee : B b b = B a a) :
    let v := plus a (S two b)
    let T := p3djGeneratedReflectionExpr (cnna113TiltedProjector A J r)
    (r * B v v = 𝟙 → ∀ x y, B (ev T x) (ev T y) = B x y) ∧
    B a (ev T a) = (two * (r * B a a)) * B a a + -B a a ∧
    B a (ev T b) = (two * (r * (two * B a a))) * B a a := by
  dsimp only
  let v := plus a (S two b)
  let X := cnna113TiltedProjector A J r
  let T := p3djGeneratedReflectionExpr X
  have hr := cnna113_tilted_projector_rank g A J a b r hA hJ
  have hab : B a v = B a a := by
    dsimp only [v]
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ab,mul_zero,add_zero]
  have hva : B v a = B a a := (omegaHaarCompletion_pair_comm g v a).trans hab
  have hvb : B v b = two * B a a := by
    dsimp only [v]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,ab,ee,zero_add]
  refine ⟨?_,?_,?_⟩
  · intro hn x y
    have hh : ev X v = v := by
      change ev X v = v
      rw [hr v,hn,omegaHaarCompletion_scale_one]
    exact p3dj_generated_reflection_pair g X
      (p3dj_rank_selfAdjoint g X v r hr) (p3dj_rank_idem g X v r hr hh) x y
  · change B a (plus (S two (ev X a)) (S (-𝟙) a)) = _
    rw [hr a,omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      hab,hva,neg_mul,one_mul]
  · change B a (plus (S two (ev X b)) (S (-𝟙) b)) = _
    rw [hr b,omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      hab,hvb,ab,mul_zero,add_zero]

theorem cnna113_rank_transfer_cross (L T : R181ResponseExpr) (a b : H) (u l m : TreeR QStar)
    (hL : ∀ x, ev L x = S (u * B a x) a)
    (hl : B a (ev T a) = l) (hm : B a (ev T b) = m) :
    B (ev T a) (ev L (ev T b)) + B (ev T b) (ev L (ev T a)) =
      (u * m) * l + (u * l) * m := by
  rw [hL (ev T b),hL (ev T a),omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm g (ev T a) a,omegaHaarCompletion_pair_comm g (ev T b) a,hl,hm]

private def qTwo : QStar := 𝟙+𝟙
private def qFive : QStar := natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))

private theorem castTwo : two = TreeR.ofQ qTwo := by
  unfold omegaRealTwo qTwo
  rw [TreeR.ofQ_add,TreeR.ofQ_one]

private theorem castMulInverse (s q : QStar) (hs : s ≠ 𝟘) (hq : q ≠ 𝟘) :
    TreeR.ofQ (inv (s*q)) * TreeR.ofQ q = TreeR.ofQ (inv s) := by
  rw [← TreeR.ofQ_mul,TOField.inv_mul_distrib hs hq,mul_assoc,inv_mul_cancel' hq,mul_one]

private theorem normalizedCross (u k q c d : TreeR QStar)
    (hu : u*q = 𝟙) (hk : k*(q+q) = 𝟙) :
    k*((u*(d*q))*(c*q) + (u*(c*q))*(d*q)) = c*d := by
  rw [mul_left_comm u d q,mul_left_comm u c q,hu,mul_one,mul_one,
    ← mul_assoc d c q,← mul_assoc c d q,mul_comm d c,
    ← left_distrib, mul_left_comm k (c*d),hk,mul_one]

theorem cnna113_generated_transfer_exact (A J L : R181ResponseExpr) (a b : H) (q : QStar)
    (hq : q ≠ 𝟘) (hA : ∀ x, ev A x = S (B a x) a) (hJ : ev J a = b)
    (hL : ∀ x, ev L x = S (TreeR.ofQ (inv q) * B a x) a)
    (ha : B a a = TreeR.ofQ q) (hb : B b b = TreeR.ofQ q) (hab : B a b = 𝟘) :
    let k := TreeR.ofQ (inv (q+q))
    let T := p3djGeneratedReflectionExpr (cnna113TiltedProjector A J (TreeR.ofQ (inv (qFive*q))))
    (∀ x y, B (ev T x) (ev T y) = B x y) ∧
    cnna113CoherentRead g (ev T a) (ev T b) k (cls L) =
      cnna113MixtureRead g (ev T a) (ev T b) k (cls L) +
        TreeR.ofQ (-(qTwo*(qFive+𝟙)) * inv (qFive*qFive)) := by
  dsimp only
  let k := TreeR.ofQ (inv (q+q))
  let r := TreeR.ofQ (inv (qFive*q))
  let v := plus a (S two b)
  let T := p3djGeneratedReflectionExpr (cnna113TiltedProjector A J r)
  have he := cnna113_tilted_reflection_readout g A J a b r hA hJ hab (hb.trans ha.symm)
  dsimp only at he
  have hfive : qFive ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
  have htwo : qTwo ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
  have hnorm : B v v = TreeR.ofQ (qFive*q) := by
    dsimp only [v]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,hab,(omegaHaarCompletion_pair_comm g b a).trans hab,
      mul_zero,add_zero,zero_add,ha,hb,castTwo,← TreeR.ofQ_mul,← TreeR.ofQ_mul,
      ← TreeR.ofQ_add]
    apply congrArg TreeR.ofQ
    calc
      q + qTwo * (qTwo*q) = (𝟙 + qTwo*qTwo)*q := by
        rw [right_distrib,one_mul,mul_assoc]
      _ = qFive*q := congrArg (fun w : QStar => w*q)
        (of_decide_eq_true (inst := decEqK _ _) rfl)
  have hvr : r * B v v = 𝟙 := by
    rw [hnorm]
    unfold r
    rw [← TreeR.ofQ_mul,inv_mul_cancel' ((fun hz => mul_ne_zero' hfive hq hz)),TreeR.ofQ_one]
  have hcoef : r * TreeR.ofQ q = TreeR.ofQ (inv qFive) := castMulInverse qFive q hfive hq
  let c : QStar := qTwo*inv qFive + -𝟙
  let d : QStar := qTwo*(qTwo*inv qFive)
  have hl : B a (ev T a) = TreeR.ofQ c * TreeR.ofQ q := by
    change B a (ev T a) = _
    rw [he.2.1,ha,hcoef,castTwo]
    unfold c
    rw [TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one,TreeR.ofQ_mul,right_distrib,neg_mul,one_mul]
  have hm : B a (ev T b) = TreeR.ofQ d * TreeR.ofQ q := by
    change B a (ev T b) = _
    rw [he.2.2,ha,mul_left_comm r two,hcoef,castTwo]
    rfl
  have hu : TreeR.ofQ (inv q)*TreeR.ofQ q = 𝟙 := by
    rw [← TreeR.ofQ_mul,inv_mul_cancel' hq,TreeR.ofQ_one]
  have hqq : q+q ≠ 𝟘 := by
    have ht : q+q = qTwo*q := by unfold qTwo; rw [right_distrib,one_mul]
    rw [ht]
    exact fun hz => mul_ne_zero' htwo hq hz
  have hk : k * (TreeR.ofQ q + TreeR.ofQ q) = 𝟙 := by
    unfold k
    rw [← TreeR.ofQ_add,← TreeR.ofQ_mul,inv_mul_cancel' hqq,TreeR.ofQ_one]
  refine ⟨he.1 hvr,?_⟩
  change cnna113CoherentRead g (ev T a) (ev T b) k (cls L) = _
  rw [cnna113_coherence_defect]
  change cnna113MixtureRead g (ev T a) (ev T b) k (cls L) +
    k * (B (ev T a) (ev L (ev T b)) + B (ev T b) (ev L (ev T a))) = _
  rw [cnna113_rank_transfer_cross g L T a b _ _ _ hL hl hm, normalizedCross _ _ _ _ _ hu hk,← TreeR.ofQ_mul]
  apply congrArg (fun z : TreeR QStar => cnna113MixtureRead g (ev T a) (ev T b) k (cls L) + z)
  apply congrArg TreeR.ofQ
  have hc : c = (qTwo + -qFive)*inv qFive := by
    unfold c
    rw [right_distrib,neg_mul,mul_inv_cancel' hfive]
  have hd : d = (qTwo*qTwo)*inv qFive := (mul_assoc _ _ _).symm
  rw [hc,hd,mul_mul_mul_comm,← TOField.inv_mul_distrib hfive hfive]
  apply congrArg (fun z : QStar => z * inv (qFive*qFive))
  exact of_decide_eq_true (inst := decEqK _ _) rfl

theorem cnna113_aligned_sibling_no_update (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLT b d) (c i j e : Child (r248Arity b)) (t : R248Word b) (hn : i.idx ≠ j.idx) :
    let x := omegaSelectedWordNode TreeN.zero o (i :: appL t [c])
    let y := omegaSelectedWordNode TreeN.zero o (j :: appL t [c])
    let a := cnna113ResidualAt o x b d (TreeN.le_of_lt h) e
    let v := cnna113ResidualAt o y b d (TreeN.le_of_lt h) e
    let k := TreeR.ofQ (inv (cnna111ResidualNormQ b d+cnna111ResidualNormQ b d))
    let R : R185Region := fun z => r185ConeRegion ⟨x,d⟩ z ∨ r185ConeRegion ⟨y,d⟩ z
    let L := r181AlgebraClass o (cnna111ResidualProjExpr x b d e)
    ∃ T : R181ResponseExpr,
      (∀ m n, omegaHaarCompletion_pair o (r181ResponseEval o T m) (r181ResponseEval o T n) =
        omegaHaarCompletion_pair o m n) ∧ r185RegionAlgebra o R L ∧
      ¬ ∃ rule : ({Y : R181ResponseAlgebra o // r185RegionAlgebra o R Y} → TreeR QStar) → TreeR QStar,
        rule (cnna113RegionalRestriction o R (cnna113CoherentRead o a v k)) =
          cnna113CoherentRead o (r181ResponseEval o T a) (r181ResponseEval o T v) k L ∧
        rule (cnna113RegionalRestriction o R (cnna113MixtureRead o a v k)) =
          cnna113MixtureRead o (r181ResponseEval o T a) (r181ResponseEval o T v) k L := by
  dsimp only
  let l := TreeN.le_of_lt h
  let x := omegaSelectedWordNode TreeN.zero o (i :: appL t [c])
  let y := omegaSelectedWordNode TreeN.zero o (j :: appL t [c])
  let a := cnna113ResidualAt o x b d l e
  let v := cnna113ResidualAt o y b d l e
  let m := cnna113ResidualAt o o b d l c
  let q := cnna111ResidualNormQ b d
  let w := omegaNoteDecay (TreeN.succ b) (Word.depth (e :: i :: t)) * q
  let A := cnna111ResidualLineExpr x b d e
  let D := cnna111ResidualLineExpr y b d e
  let M := cnna111ResidualLineExpr o b d c
  let L := cnna111ResidualProjExpr x b d e
  let J := cnna113SwapExpr A D M (TreeR.ofQ (inv q)) (TreeR.ofQ (inv (w*w)))
  let T := p3djGeneratedReflectionExpr (cnna113TiltedProjector A J (TreeR.ofQ (inv (qFive*q))))
  let R : R185Region := fun z => r185ConeRegion ⟨x,d⟩ z ∨ r185ConeRegion ⟨y,d⟩ z
  let k := TreeR.ofQ (inv (q+q))
  let C := omegaHaarCompletion_pair o
  let E := r181ResponseEval o
  have ha := cnna113_residual_at_fixed o x b d l e
  have hb := cnna113_residual_at_fixed o y b d l e
  have hxy := cnna111_aligned_sibling_disjoint o b d c i j t hn
  have hab := cnna111_disjoint_fixed_pair o ⟨x,d⟩ ⟨y,d⟩ hxy a v ha hb
  have hq := cnna111_residual_norm_nonzero b d h
  have hna := cnna113_residual_at_norm o x b d l e
  have hnb := cnna113_residual_at_norm o y b d l e
  have hma : C m a = TreeR.ofQ w := cnna113_aligned_residual_pair o b d l c e (i::t)
  have hvm : C v m = TreeR.ofQ w := by
    change omegaHaarCompletion_pair o v m = _
    rw [omegaHaarCompletion_pair_comm]
    exact cnna113_aligned_residual_pair o b d l c e (j::t)
  have hw : w ≠ 𝟘 := fun hz => mul_ne_zero' (omegaNoteDecay_ne_zero _ _) hq hz
  have hcoef : TreeR.ofQ (inv (w*w)) * (C v m * C m a) = 𝟙 := by
    rw [hvm,hma,← TreeR.ofQ_mul,← TreeR.ofQ_mul,inv_mul_cancel' (fun hz => mul_ne_zero' hw hw hz),TreeR.ofQ_one]
  have hu : TreeR.ofQ (inv q) * C a a = 𝟙 := by
    change TreeR.ofQ (inv q) * omegaHaarCompletion_pair o a a = 𝟙
    rw [hna,← TreeR.ofQ_mul,inv_mul_cancel' hq,TreeR.ofQ_one]
  have hA := cnna113_residual_at_rank o x b d l e
  have hv := cnna113_swap_expr_actions o A D M a v m _ _ hA
    (cnna113_residual_at_rank o y b d l e) (cnna113_residual_at_rank o o b d l c)
    hcoef hu (hnb.trans hna.symm) hab
  have hL : ∀ z, E L z = omegaHaarCompletion_scale o (TreeR.ofQ (inv q) * C a z) a :=
    cnna111_unit_rank_eval o A a q hA
  have hX : OmegaHaarAnchorLE (r249Base x b) ⟨x,d⟩ := ⟨l,OmegaSelectedWordReach.origin⟩
  have hdeep (f : TreeN) (hf : TreeN.PathLE f d) : OmegaHaarAnchorLE (r249Deep x b f [e]) ⟨x,d⟩ :=
    ⟨hf,OmegaSelectedWordReach.next x OmegaSelectedWordReach.origin (omegaHaarStageChildIncl b d l e)⟩
  have hreg : r185RegionAlgebra o R (r181AlgebraClass o L) := by
    refine ⟨L,?_,rfl⟩
    exact r185RegionExpr_mono _ R (fun z hz => Or.inl hz) L
      (cnna111_residual_proj_region x b d e ⟨x,d⟩ hX
        (hdeep (TreeN.succ b) (TreeN.succ_le_of_lt h)) (hdeep d (TreeN.le_refl d)))
  have ht := cnna113_generated_transfer_exact o A J L a v q hq hA hv.1 hL hna hnb hab
  dsimp only at ht
  have hq5 : qFive ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
  have hnum : -(qTwo*(qFive+𝟙)) ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
  have hgap : TreeR.ofQ (-(qTwo*(qFive+𝟙)) * inv (qFive*qFive)) ≠ 𝟘 := by
    intro hz
    rw [← TreeR.ofQ_zero] at hz
    exact mul_ne_zero' hnum (TOField.inv_ne_zero (fun he => mul_ne_zero' hq5 hq5 he))
      (TreeR.ofQ_injective hz)
  refine ⟨T,ht.1,hreg,?_⟩
  rintro ⟨rule,hp,hm⟩
  have hs := cnna113_split_restriction o ⟨x,d⟩ ⟨y,d⟩ hxy a v ha hb k
  change cnna113RegionalRestriction o R (cnna113CoherentRead o a v k) =
    cnna113RegionalRestriction o R (cnna113MixtureRead o a v k) at hs
  have he := hp.symm.trans ((congrArg rule hs).trans hm)
  change cnna113CoherentRead o (E T a) (E T v) k (r181AlgebraClass o L) =
    cnna113MixtureRead o (E T a) (E T v) k (r181AlgebraClass o L) at he
  rw [ht.2] at he
  have hh := congrArg (fun z => -cnna113MixtureRead o (E T a) (E T v) k (r181AlgebraClass o L) + z) he
  rw [← add_assoc,neg_add_cancel,zero_add] at hh
  exact hgap hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnna113TiltedProjector
#print axioms LocalStar.Rootless.cnna113_tilted_projector_rank
#print axioms LocalStar.Rootless.cnna113_tilted_reflection_readout
#print axioms LocalStar.Rootless.cnna113_rank_transfer_cross

#print axioms LocalStar.Rootless.cnna113_generated_transfer_exact

#print axioms LocalStar.Rootless.cnna113_aligned_sibling_no_update
