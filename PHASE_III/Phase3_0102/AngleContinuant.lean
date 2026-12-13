import Phase3_0102.AngleIterationReadout
import Phase3_0099.ActionContinuant
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy PolyId

private def va : PE := PE.var TreeN.zero
private def vb : PE := PE.var TreeN.one
private def vx : PE := PE.var TreeN.two
private def vy : PE := PE.var (TreeN.succ TreeN.two)

private theorem imagRecCert : polyCheck
    (vb*(va*vx + -(vb*vy)) + va*(vb*vx+va*vy))
    ((va+va)*(vb*vx+va*vy) + -((va*va+vb*vb)*vy)) = true := by decide +kernel

theorem p3cz_rotation_imag_recurrence (q : r173RotationCoord) (hq : r173RotationUnit q) (n : TreeN) :
    (r240Powers q (TreeN.succ (TreeN.succ n))).2 =
      (q.1+q.1)*(r240Powers q (TreeN.succ n)).2 + -(r240Powers q n).2 := by
  let a := q.1
  let b := q.2
  let x := (r240Powers q n).1
  let y := (r240Powers q n).2
  change a*a+b*b = 𝟙 at hq
  change b*(a*x + -(b*y))+a*(b*x+a*y) = (a+a)*(b*x+a*y)+ -y
  have hc : b*(a*x + -(b*y))+a*(b*x+a*y) =
      (a+a)*(b*x+a*y)+ -((a*a+b*b)*y) :=
    polyCheck_sound (lookup [a,b,x,y]) imagRecCert
  rw [hq,one_mul] at hc
  exact hc

theorem p3cz_rotation_imag_continuant (q : r173RotationCoord) (hq : r173RotationUnit q)
    (a : QStar) (ha : q.1 = TreeR.ofQ a) (n : TreeN) :
    (r240Powers q n).2 = q.2*TreeR.ofQ (cnnaActionContinuantPair a n).1 ∧
    (r240Powers q (TreeN.succ n)).2 = q.2*TreeR.ofQ (cnnaActionContinuantPair a n).2 := by
  induction n with
  | nil =>
    constructor
    · change 𝟘 = q.2*TreeR.ofQ (𝟘 : QStar)
      rw [TreeR.ofQ_zero,mul_zero]
    · change (r240Powers q TreeN.one).2 = q.2*TreeR.ofQ (cnnaActionContinuantPair a []).2; rw [r240_power_one]
      change q.2 = q.2*TreeR.ofQ (𝟙 : QStar)
      rw [TreeR.ofQ_one,mul_one]
  | cons c n ih =>
    cases c
    constructor
    · exact ih.2
    · change (r240Powers q (TreeN.succ (TreeN.succ n))).2 = _
      rw [p3cz_rotation_imag_recurrence q hq n,ih.1,ih.2]
      change (q.1+q.1)*(q.2*TreeR.ofQ (cnnaActionContinuantPair a n).2) +
        -(q.2*TreeR.ofQ (cnnaActionContinuantPair a n).1) =
        q.2*TreeR.ofQ ((a+a)*(cnnaActionContinuantPair a n).2 + -(cnnaActionContinuantPair a n).1)
      rw [TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,← ha,left_distrib,mul_neg,
        mul_left_comm (q.1+q.1) q.2]

private theorem imagSquareCert : polyCheck
    (((PE.one+PE.one)*(va*vb))*((PE.one+PE.one)*(va*vb)))
    ((((PE.one+PE.one)*(PE.one+PE.one))*vb)*((va*va)*vb)) = true := by decide +kernel

theorem p3cz_mode_imag_square (l r : TreeR QStar) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) :
    (r240ModeCoord l r).2*(r240ModeCoord l r).2 =
      (omegaRealTwo*omegaRealTwo)*((𝟙 + -l)*l) := by
  let e := (𝟙 + -l)*l
  change (omegaRealTwo*(r*e))*(omegaRealTwo*(r*e)) = (omegaRealTwo*omegaRealTwo)*e
  have hh : (omegaRealTwo*(r*e))*(omegaRealTwo*(r*e)) =
      ((omegaRealTwo*omegaRealTwo)*e)*((r*r)*e) :=
    polyCheck_sound (lookup [r,e]) imagSquareCert
  rw [hr,mul_one] at hh
  exact hh

theorem p3cz_rational_angle_leakage (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (hm : OmegaHaarAngleMode p a d (TreeR.ofQ l) U) (hp : (𝟘 : QStar) < (𝟙 + -l)*l) (n : TreeN) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a (omegaHaarCompletion_responseIterate p a d n U)) =
      TreeR.ofQ ((((𝟙+𝟙)*(𝟙+𝟙))*((𝟙 + -l)*l))*
        ((cnnaActionContinuantPair ((𝟙+𝟙)*l + -𝟙) n).1*(cnnaActionContinuantPair ((𝟙+𝟙)*l + -𝟙) n).1)) *
        omegaHaarCompletion_energy p U := by
  let r := r240RationalNormalizer l
  let q := r240ModeCoord (TreeR.ofQ l) r
  let t := (𝟙+𝟙)*l + -𝟙
  let c := (cnnaActionContinuantPair t n).1
  have hr := r240_rational_normalizer l hp
  have hq := r240_mode_coord_unit (TreeR.ofQ l) r hr
  have ht : q.1 = TreeR.ofQ t := by
    change omegaRealTwo*TreeR.ofQ l + -𝟙 = TreeR.ofQ ((𝟙+𝟙)*l + -𝟙)
    rw [TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one] <;> rfl
  have hc := (p3cz_rotation_imag_continuant q hq t ht n).1
  rw [p3cz_iterate_angle_leakage p a d (TreeR.ofQ l) r U hm hr]
  change ((r240Powers q n).2*(r240Powers q n).2)*omegaHaarCompletion_energy p U = _
  rw [hc]
  have hs : (q.2*TreeR.ofQ c)*(q.2*TreeR.ofQ c) =
      (q.2*q.2)*(TreeR.ofQ c*TreeR.ofQ c) := by
    calc
      _ = q.2*(TreeR.ofQ c*(q.2*TreeR.ofQ c)) := mul_assoc _ _ _
      _ = q.2*(q.2*(TreeR.ofQ c*TreeR.ofQ c)) := by rw [mul_left_comm (TreeR.ofQ c) q.2]
      _ = _ := (mul_assoc _ _ _).symm
  rw [hs]
  change (((r240ModeCoord (TreeR.ofQ l) r).2*(r240ModeCoord (TreeR.ofQ l) r).2)*
    (TreeR.ofQ c*TreeR.ofQ c))*omegaHaarCompletion_energy p U = _
  rw [p3cz_mode_imag_square (TreeR.ofQ l) r hr]
  change ((omegaRealTwo*omegaRealTwo)*((𝟙 + -TreeR.ofQ l)*TreeR.ofQ l))*
    (TreeR.ofQ c*TreeR.ofQ c)*omegaHaarCompletion_energy p U = _
  simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one] <;> rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cz_rotation_imag_recurrence

#print axioms LocalStar.Rootless.p3cz_rotation_imag_continuant

#print axioms LocalStar.Rootless.p3cz_mode_imag_square

#print axioms LocalStar.Rootless.p3cz_rational_angle_leakage
