import Phase3_0099.CoreCompletion

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def R : PE := PE.var TreeN.two
private def X : PE := PE.var (TreeN.succ TreeN.two)
private def P : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def XX : PE := A*X+B*P
private def PP : PE := A*P+ -(R*B*X)
private theorem reverseXCert : polyCheck (A*XX+(-B)*PP) ((A*A+R*(B*B))*X) = true := by decide +kernel
private theorem reversePCert : polyCheck (A*PP+ -(R*(-B)*XX)) ((A*A+R*(B*B))*P) = true := by decide +kernel

theorem p3cx_wave_a_neg (k r : QStar) : cnnaWaveA (-k) r = cnnaWaveA k r := by
  unfold cnnaWaveA
  rw [neg_mul,mul_neg,neg_neg]

theorem p3cx_wave_b_neg (k r : QStar) : cnnaWaveB (-k) r = -cnnaWaveB k r := by
  unfold cnnaWaveB
  rw [neg_mul,mul_neg,neg_neg,← neg_add,neg_mul]

theorem p3cx_wave_inverse (k r x z : QStar) (h : 𝟙+k*k*r ≠ 𝟘) :
    let v := cnnaWaveMode k r x z
    cnnaWaveMode (-k) r v.1 v.2 = (x,z) := by
  let a := cnnaWaveA k r
  let b := cnnaWaveB k r
  have hx : a*(a*x+b*z)+(-b)*(a*z+ -(r*b*x)) = (a*a+r*(b*b))*x :=
    polyCheck_sound (lookup [a,b,r,x,z]) reverseXCert
  have hp : a*(a*z+ -(r*b*x))+ -(r*(-b)*(a*x+b*z)) = (a*a+r*(b*b))*z :=
    polyCheck_sound (lookup [a,b,r,x,z]) reversePCert
  have hu : a*a+r*(b*b)=𝟙 := cnnaWaveCayley_unit k r h
  rw [hu,one_mul] at hx hp
  change (cnnaWaveA (-k) r*(a*x+b*z)+cnnaWaveB (-k) r*(a*z+ -(r*b*x)),
    cnnaWaveA (-k) r*(a*z+ -(r*b*x))+ -(r*cnnaWaveB (-k) r*(a*x+b*z))) = (x,z)
  rw [p3cx_wave_a_neg,p3cx_wave_b_neg]
  exact Prod.ext hx hp

theorem p3cx_core_step_inverse_read (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (k : QStar) (u : R186DiracCore q) (w : Word (Child q)) :
    let v := p3ctCoreStep q (-k) (p3ctCoreStep q k u)
    (v.2.fn w,v.1.fn w) = (u.2.fn w,u.1.fn w) := by
  dsimp only
  cases w with
  | nil => rw [p3ct_core_step_constant,p3ct_core_step_constant]
  | cons c w =>
    rw [p3ct_core_step_read q (-k) (p3ctCoreStep q k u) c w]
    have he := p3ct_core_step_read q k u c w
    have hx := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    dsimp only at hx hz
    rw [hx,hz]
    have hd := r186ImplicitDen_pos (k*k) q (Word.depth (c::w)) (mul_self_nonneg k) hq hp
    rw [omegaHaarDepthRate_word] at hd
    exact p3cx_wave_inverse k _ _ _ (ne_zero_of_pos hd)

section
variable (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
variable (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
variable (hq1 : (𝟙 : QStar) ≤ natCast q) (hb1 : (𝟙 : QStar) ≤ natCast q + -𝟙)
local notation "W" => omegaHaarWeightedForm q hq
local notation "F" => omegaHaarFormNorm q hq hp
local notation "U" => p3cwCoreCompletedIterate q hq hp hq1 hb1
local notation "L" => p3cwCoreMC q hq hp hq1 hb1

private theorem clsOfEqv {Q : PosForm q} (X Y : MC Q) (h : ∀ i, FinPot.Eqv (X.seq i) (Y.seq i)) : cls X = cls Y := by
  apply (cls_eq_iff X Y).mpr
  intro j
  refine ⟨TreeN.zero,fun i _ => ?_⟩
  have he : FinPot.Eqv ((X.seq i).sub (Y.seq i)) ((Y.seq i).sub (Y.seq i)) := by
    intro w
    change (X.seq i).fn w + -(Y.seq i).fn w = (Y.seq i).fn w + -(Y.seq i).fn w
    rw [h i w]
  rw [Q.sq_congr he,Q.sq_sub_self]
  exact epsq_nonneg j

theorem p3cx_completed_zero (k : QStar) (X : Comp W) (Y : Comp F) : U k TreeN.zero X Y = (X,Y) := by
  refine Quotient.inductionOn₂ X Y ?_
  intro x y
  change (cls (L k TreeN.zero x y).1,cls (L k TreeN.zero x y).2) = (cls x,cls y)
  apply Prod.ext
  · exact clsOfEqv q _ _ (fun i w => rfl)
  · exact clsOfEqv q _ _ (fun i w => rfl)

theorem p3cx_completed_add (k : QStar) (m n : TreeN) (X : Comp W) (Y : Comp F) :
    U k (m+n) X Y = U k m (U k n X Y).1 (U k n X Y).2 := by
  refine Quotient.inductionOn₂ X Y ?_
  intro x y
  let v := L k n x y
  change (cls (L k (m+n) x y).1,cls (L k (m+n) x y).2) = (cls (L k m v.1 v.2).1,cls (L k m v.1 v.2).2)
  apply Prod.ext
  · apply clsOfEqv q
    intro i w
    change (p3cuCoreIterate q k (m+n) (x.seq i,y.seq i)).1.fn w = (p3cuCoreIterate q k m (p3cuCoreIterate q k n (x.seq i,y.seq i))).1.fn w
    exact congrArg (fun z : R186DiracCore q => z.1.fn w) (p3cu_core_iterate_add q k m n _)
  · apply clsOfEqv q
    intro i w
    change (p3cuCoreIterate q k (m+n) (x.seq i,y.seq i)).2.fn w = (p3cuCoreIterate q k m (p3cuCoreIterate q k n (x.seq i,y.seq i))).2.fn w
    exact congrArg (fun z : R186DiracCore q => z.2.fn w) (p3cu_core_iterate_add q k m n _)

theorem p3cx_completed_inverse_step (k : QStar) (X : Comp W) (Y : Comp F) :
    U (-k) TreeN.one (U k TreeN.one X Y).1 (U k TreeN.one X Y).2 = (X,Y) := by
  refine Quotient.inductionOn₂ X Y ?_
  intro x y
  let v := L k TreeN.one x y
  change (cls (L (-k) TreeN.one v.1 v.2).1,cls (L (-k) TreeN.one v.1 v.2).2) = (cls x,cls y)
  apply Prod.ext
  · apply clsOfEqv q
    intro i w
    exact congrArg Prod.snd (p3cx_core_step_inverse_read q hq hp k (x.seq i,y.seq i) w)
  · apply clsOfEqv q
    intro i w
    exact congrArg Prod.fst (p3cx_core_step_inverse_read q hq hp k (x.seq i,y.seq i) w)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cx_wave_a_neg
#print axioms LocalStar.Rootless.p3cx_wave_b_neg
#print axioms LocalStar.Rootless.p3cx_wave_inverse
#print axioms LocalStar.Rootless.p3cx_core_step_inverse_read
#print axioms LocalStar.Rootless.p3cx_completed_zero
#print axioms LocalStar.Rootless.p3cx_completed_add
#print axioms LocalStar.Rootless.p3cx_completed_inverse_step
