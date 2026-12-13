import Phase3_0104.MixedWitness
import Rootless_Global.G716HaarResponseHistories
import Rootless_Global.G570HaarAngleEigenplane

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def cnnaPrimitivePullback (d : OmegaHaarAnchorIndex) (X : R181ResponseExpr) : R181ResponseExpr :=
  .product (r186ReflectionExpr d) (.product X (r186ReflectionExpr d))

def cnnaPrimitiveObservationBracket (a d : OmegaHaarAnchorIndex) : R181ResponseExpr :=
  let X := cnnaPrimitivePullback d (.sector a)
  .sum (.product (.sector a) X) (.scale (-𝟙) (.product X (.sector a)))

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "R" => omegaHaarCompletion_reflection g
local notation "S" => omegaHaarCompletion_scale g
local notation "Z" => omegaHaarCompletion_zero g
local notation "ev" => r181ResponseEval g
local notation "cls" => r181AlgebraClass g

theorem cnna_primitive_pullback_eval (a d : OmegaHaarAnchorIndex) (u : H) :
    ev (cnnaPrimitivePullback d (.sector a)) u = R d (P a (R d u)) := by
  change ev (r186ReflectionExpr d) (P a (ev (r186ReflectionExpr d) u)) = _
  rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval]

theorem cnna_cone_cross_pair_zero (a : OmegaHaarAnchorIndex) (u z : H)
    (hu : P a u = u) (hz : P a z = Z) (X : R181ResponseAlgebra g)
    (hX : r185RegionAlgebra g (r185ConeRegion a) X) :
    B z (r181AlgebraRep g X u) = 𝟘 := by
  have hc := congrFun (congrArg (r181AlgebraRep g) (r185Cone_parent_central g a X hX)) u
  rw [r181AlgebraMul_rep,r181AlgebraMul_rep] at hc
  change P a (r181AlgebraRep g X u) = r181AlgebraRep g X (P a u) at hc
  rw [hu] at hc
  calc
    _ = B z (P a (r181AlgebraRep g X u)) := congrArg (B z) hc.symm
    _ = B (P a z) (r181AlgebraRep g X u) := (omegaHaarCompletion_reminimize_selfAdjoint g a _ _).symm
    _ = 𝟘 := by rw [hz,omegaHaarCompletion_pair_zero_left]

theorem cnna_primitive_transverse_norm (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (u : H) (h : OmegaHaarAngleMode g a d l u) :
    let z := omegaHaarAngleTransverse g d l u
    B z z = (𝟙 + -l) * (l * B u u) := by
  dsimp only
  let z := omegaHaarAngleTransverse g d l u
  have hu := omegaHaarAngleTransverse_orthogonal g a d l u h
  have hz : B z u = 𝟘 := (omegaHaarCompletion_pair_comm g z u).trans hu
  have he : B z z = B z (P d u) := by
    change B z (omegaHaarCompletion_difference g (P d u) (S l u)) = B z (P d u)
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hz,mul_zero,neg_zero,add_zero]
  change B z z = _
  rw [he,← omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarAngleTransverse_projector g d l u,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_comm g (P d u) u,omegaHaarAngleMode_pair_projector g a d l u h]

theorem cnna_primitive_pullback_cross (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (u : H) (h : OmegaHaarAngleMode g a d l u) :
    let z := omegaHaarAngleTransverse g d l u
    B z (ev (cnnaPrimitivePullback d (.sector a)) u) =
      (omegaRealTwo*l + -𝟙) * (omegaRealTwo * B z z) := by
  dsimp only
  let z := omegaHaarAngleTransverse g d l u
  have hzu : B z u = 𝟘 := (omegaHaarCompletion_pair_comm g z u).trans
    (omegaHaarAngleTransverse_orthogonal g a d l u h)
  have he : B z z = B z (P d u) := by
    change B z (omegaHaarCompletion_difference g (P d u) (S l u)) = B z (P d u)
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hzu,mul_zero,neg_zero,add_zero]
  have hp (x : H) : B x (P a (R d u)) =
      (omegaRealTwo*l + -𝟙) * B x u := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
      omegaHaarAngleMode_product g a d l u h,h.1,omegaHaarCompletion_scale_mul,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      right_distrib,neg_mul,one_mul]
  change B z (ev (cnnaPrimitivePullback d (.sector a)) u) = _
  rw [cnna_primitive_pullback_eval,← omegaHaarCompletion_reflection_selfAdjoint,
    hp,omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_reflection_right,
    hzu,neg_zero,add_zero,← he]

theorem cnna_primitive_bracket_cross (a d : OmegaHaarAnchorIndex) (u z : H)
    (hu : P a u = u) (hz : P a z = Z) :
    B z (ev (cnnaPrimitiveObservationBracket a d) u) =
      -B z (ev (cnnaPrimitivePullback d (.sector a)) u) := by
  let X := cnnaPrimitivePullback d (.sector a)
  change B z (omegaHaarCompletion_add g (P a (ev X u)) (S (-𝟙) (ev X (P a u)))) = _
  rw [omegaHaarCompletion_pair_add_right,← omegaHaarCompletion_reminimize_selfAdjoint,
    hz,omegaHaarCompletion_pair_zero_left,zero_add,hu,omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]

theorem cnna_primitive_pullback_symmetric (a d : OmegaHaarAnchorIndex) (u z : H) :
    B (ev (cnnaPrimitivePullback d (.sector a)) u) z =
      B u (ev (cnnaPrimitivePullback d (.sector a)) z) := by
  rw [cnna_primitive_pullback_eval,cnna_primitive_pullback_eval,
    omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,
    omegaHaarCompletion_reflection_selfAdjoint]

theorem cnna_primitive_exits_cone (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (u : H) (h : OmegaHaarAngleMode g a d l u)
    (hn : (omegaRealTwo*l + -𝟙) *
      (omegaRealTwo * B (omegaHaarAngleTransverse g d l u) (omegaHaarAngleTransverse g d l u)) ≠ 𝟘) :
    r185RegionAlgebra g (r185ConeRegion a) (cls (.sector a)) ∧
    ¬ r185RegionAlgebra g (r185ConeRegion a) (cls (cnnaPrimitivePullback d (.sector a))) := by
  refine ⟨r185RegionAlgebra_sector g _ a (omegaHaarAnchorLE_refl a),?_⟩
  intro hl
  have hz := cnna_cone_cross_pair_zero g a u (omegaHaarAngleTransverse g d l u) h.1
    (omegaHaarAngleTransverse_projector_zero g a d l u h) _ hl
  change B (omegaHaarAngleTransverse g d l u) (ev (cnnaPrimitivePullback d (.sector a)) u) = 𝟘 at hz
  rw [cnna_primitive_pullback_cross g a d l u h] at hz
  exact hn hz

end

theorem cnna_binary_senary_primitive_witness (o : OmegaNode TreeN.zero) :
    let b := TreeN.zero
    let d := TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))
    let w := [p3daBinaryChild,p3daBinaryChild]
    let a := r249Base o b
    let k := r249Deep o b d w
    let u := r249Eta o b w
    let l := TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one))
    let z := omegaHaarAngleTransverse o k l u
    let X := cnnaPrimitivePullback k (.sector a)
    omegaHaarCompletion_pair o z z ≠ 𝟘 ∧
    omegaHaarCompletion_pair o z (r181ResponseEval o X u) = -omegaHaarCompletion_pair o z z ∧
    r185RegionAlgebra o (r185ConeRegion a) (r181AlgebraClass o (.sector a)) ∧
    ¬ r185RegionAlgebra o (r185ConeRegion a) (r181AlgebraClass o X) := by
  dsimp only
  let b := TreeN.zero
  let d := TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))
  let w := [p3daBinaryChild,p3daBinaryChild]
  let a := r249Base o b
  let k := r249Deep o b d w
  let u := r249Eta o b w
  let l := TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one))
  let z := omegaHaarAngleTransverse o k l u
  let X := cnnaPrimitivePullback k (.sector a)
  let B := omegaHaarCompletion_pair o
  have hmode : OmegaHaarAngleMode o a k l u := by
    have h := r249_eta_angleMode o b d (TreeN.zero_le d) w
    change OmegaHaarAngleMode o a k (r249CL b d w) u at h
    rw [cnnaMixedBinarySixAngle] at h
    exact h
  have hmul : (omegaRealTwo*l + -𝟙)*omegaRealTwo = -(𝟙 : TreeR QStar) := by
    have htwo : omegaRealTwo = TreeR.ofQ (𝟙+𝟙 : QStar) := by
      unfold omegaRealTwo
      rw [TreeR.ofQ_add,TreeR.ofQ_one]
    rw [htwo]
    unfold l
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]
    apply congrArg TreeR.ofQ
    exact of_decide_eq_true (inst := decEqK _ _) rfl
  have hzn : B z z = (𝟙 + -l) * (l * B u u) := cnna_primitive_transverse_norm o a k l u hmode
  have hn : B z z ≠ 𝟘 := by
    rw [hzn]
    have h1 : (𝟙 + -l) ≠ 𝟘 := by
      intro he
      unfold l at he
      rw [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_zero] at he
      exact (of_decide_eq_false (inst := decEqK _ _) rfl) (TreeR.ofQ_injective he)
    have h2 : l ≠ 𝟘 := by
      intro he
      unfold l at he
      rw [← TreeR.ofQ_zero] at he
      exact (of_decide_eq_false (inst := decEqK _ _) rfl) (TreeR.ofQ_injective he)
    have h3 : B u u ≠ 𝟘 := by
      intro he
      exact r249_eta_nonzero o b p3daBinaryChild [p3daBinaryChild]
        ((omegaHaarCompletion_pair_definite o u).mp he)
    exact TreeR.mul_ne_zero' h1 (TreeR.mul_ne_zero' h2 h3)
  have hcross : B z (r181ResponseEval o X u) = -B z z := by
    have h := cnna_primitive_pullback_cross o a k l u hmode
    change B z (r181ResponseEval o X u) = (omegaRealTwo*l + -𝟙)*(omegaRealTwo*B z z) at h
    rw [← mul_assoc,hmul,neg_mul,one_mul] at h
    exact h
  refine ⟨hn,hcross,cnna_primitive_exits_cone o a k l u hmode ?_⟩
  · change (omegaRealTwo*l + -𝟙) * (omegaRealTwo*B z z) ≠ 𝟘
    rw [← mul_assoc,hmul,neg_mul,one_mul]
    intro he
    apply hn
    have hh := congrArg (fun x : TreeR QStar => -x) he
    rw [neg_neg,neg_zero] at hh
    exact hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaPrimitivePullback
#print axioms LocalStar.Rootless.cnna_primitive_pullback_eval
#print axioms LocalStar.Rootless.cnna_cone_cross_pair_zero
#print axioms LocalStar.Rootless.cnna_primitive_transverse_norm
#print axioms LocalStar.Rootless.cnna_primitive_pullback_cross
#print axioms LocalStar.Rootless.cnna_primitive_exits_cone
#print axioms LocalStar.Rootless.cnna_binary_senary_primitive_witness

#print axioms LocalStar.Rootless.cnnaPrimitiveObservationBracket
#print axioms LocalStar.Rootless.cnna_primitive_bracket_cross
#print axioms LocalStar.Rootless.cnna_primitive_pullback_symmetric
