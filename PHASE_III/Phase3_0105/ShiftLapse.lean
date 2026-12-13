import Phase3_0099.ActionContinuant
import Phase3_0098.WaveVariation
import RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation

open CSR CRing TField TOField
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

theorem cnnaADM_rate_succ (q n : TreeN) :
    omegaHaarEnergyRate q (TreeN.succ n) = natCast q * omegaHaarEnergyRate q n := by
  change (natCast q + -𝟙)*(natCast q*omegaWordLevelCount q n) =
    natCast q*((natCast q + -𝟙)*omegaWordLevelCount q n)
  rw [mul_left_comm]

theorem cnnaADM_spine_height (v : OmegaNode TreeN.zero) :
    omegaHeight TreeN.zero (omegaTranslate TreeN.zero TreeZ.oneZ v) = omegaHeight TreeN.zero v + TreeZ.oneZ :=
  r237_height_translate TreeZ.oneZ v

theorem cnnaADM_mode_zero (k r : QStar) : cnnaWaveMode k r 𝟘 𝟘 = (𝟘,𝟘) := by
  unfold cnnaWaveMode
  dsimp only
  simp only [mul_zero,neg_zero,add_zero]

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def R : PE := PE.var TreeN.two
private def X : PE := PE.var (TreeN.succ TreeN.two)
private def Y : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def C : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
private def S : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))

private theorem phaseCert : polyCheck (A*A*(B*B*R)) ((A*B)*(A*B)*R) = true := by decide +kernel
private theorem potentialCert : polyCheck (A*(B*B*R)) (B*((A*B)*R)) = true := by decide +kernel
private theorem actionCert : polyCheck
    ((S*A)*((C*Y + -(C*X))*(C*Y + -(C*X))) + -((S*B)*((C*X+C*Y)*(C*X+C*Y))))
    ((S*(C*C))*(A*((Y + -X)*(Y + -X)) + -(B*((X+Y)*(X+Y))))) = true := by decide +kernel
private theorem firstCert : polyCheck
    (A*(C*X)+B*(S*C*Y)) (C*(A*X+(S*B)*Y)) = true := by decide +kernel
private theorem secondCert : polyCheck
    (A*(S*C*Y) + -(S*S*R*B*(C*X))) (S*C*(A*Y + -(R*(S*B)*X))) = true := by decide +kernel
private theorem areaCert : polyCheck
    ((C*X)*(S*C*B) + -((C*A)*(S*C*Y))) ((S*(C*C))*(X*B + -(A*Y))) = true := by decide +kernel
private theorem energyCert : polyCheck
    ((S*C*Y)*(S*C*Y)+(S*S*R)*((C*X)*(C*X))) ((S*(S*(C*C)))*(Y*Y+R*(X*X))) = true := by decide +kernel

theorem cnnaADM_step_covariant (k l r s c x p : QStar) (ht : l*s = k) :
    let z := cnnaWaveMode k r x p
    cnnaWaveMode l (s*s*r) (c*x) (s*c*p) = (c*z.1,s*c*z.2) := by
  have hh : l*l*(s*s*r) = k*k*r := by
    calc
      _ = (l*s)*(l*s)*r := polyCheck_sound (lookup [l,s,r]) phaseCert
      _ = _ := by rw [ht]
  have ha : cnnaWaveA l (s*s*r) = cnnaWaveA k r := by
    unfold cnnaWaveA
    rw [hh]
  have hb : s*cnnaWaveB l (s*s*r) = cnnaWaveB k r := by
    unfold cnnaWaveB
    rw [hh, ← mul_assoc, left_distrib, mul_comm s l, ht]
  unfold cnnaWaveMode
  dsimp only
  rw [ha]
  apply Prod.ext
  · rw [← hb]
    exact polyCheck_sound (lookup [cnnaWaveA k r,cnnaWaveB l (s*s*r),r,x,p,c,s]) firstCert
  · rw [← hb]
    exact polyCheck_sound (lookup [cnnaWaveA k r,cnnaWaveB l (s*s*r),r,x,p,c,s]) secondCert

theorem cnnaADM_action_covariant (k l r s c x y : QStar)
    (ht : l*s = k) (hl : l ≠ 𝟘) (hk : k ≠ 𝟘) :
    cnnaModeAction l (s*s*r) (c*x) (c*y) = (s*(c*c))*cnnaModeAction k r x y := by
  have hi : inv l = s*inv k := by
    apply TField.mul_left_cancel' hl
    rw [TField.mul_inv_cancel' hl, ← mul_assoc, ht, TField.mul_inv_cancel' hk]
  have hp : l*(s*s*r) = s*(k*r) := by
    calc
      _ = s*((l*s)*r) := polyCheck_sound (lookup [l,s,r]) potentialCert
      _ = _ := by rw [ht]
  unfold cnnaModeAction
  dsimp only
  rw [hi,hp,mul_left_comm (s*(c*c))]
  apply congrArg (fun z : QStar => inv ((𝟙+𝟙)*(𝟙+𝟙) : QStar)*z)
  exact polyCheck_sound (lookup [inv k,k*r,r,x,y,c,s]) actionCert

theorem cnnaADM_action_invariant (k l r s c x y : QStar)
    (ht : l*s = k) (hl : l ≠ 𝟘) (hk : k ≠ 𝟘) (hs : s*(c*c) = 𝟙) :
    cnnaModeAction l (s*s*r) (c*x) (c*y) = cnnaModeAction k r x y := by
  rw [cnnaADM_action_covariant k l r s c x y ht hl hk,hs,one_mul]

theorem cnnaADM_phase_area (s c x p y v : QStar) :
    (c*x)*(s*c*v) + -((c*y)*(s*c*p)) = (s*(c*c))*(x*v + -(y*p)) :=
  polyCheck_sound (lookup [y,v,𝟘,x,p,c,s]) areaCert

theorem cnnaADM_energy_scale (s c r x p : QStar) :
    (s*c*p)*(s*c*p)+(s*s*r)*((c*x)*(c*x)) = (s*(s*(c*c)))*(p*p+r*(x*x)) :=
  polyCheck_sound (lookup [𝟘,𝟘,r,x,p,c,s]) energyCert

def cnnaADMShiftedStep {I : Type} (pull : I → I) (k : QStar) (r x p : I → QStar)
    (j : I) : QStar × QStar :=
  cnnaWaveMode k (r (pull j)) (x (pull j)) (p (pull j))

theorem cnnaADM_shifted_link_boundary {I : Type} (push pull : I → I) (h : ∀ i, pull (push i) = i)
    (k : QStar) (r x p : I → QStar) (i : I) (e f : QStar) (hn : 𝟙+k*k*r i ≠ 𝟘) :
    let z := cnnaADMShiftedStep pull k r x p (push i)
    p3cvWaveVariation k (r i) (x i) z.1 e f =
      (𝟙+𝟙)*(((k+k)*z.2)*f + -(((k+k)*p i)*e)) := by
  dsimp only [cnnaADMShiftedStep]
  rw [h]
  exact p3cv_wave_action_boundary k (r i) (x i) (p i) e f hn

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaADM_rate_succ
#print axioms LocalStar.Rootless.cnnaADM_spine_height
#print axioms LocalStar.Rootless.cnnaADM_mode_zero
#print axioms LocalStar.Rootless.cnnaADM_step_covariant
#print axioms LocalStar.Rootless.cnnaADM_action_covariant
#print axioms LocalStar.Rootless.cnnaADM_action_invariant
#print axioms LocalStar.Rootless.cnnaADM_phase_area
#print axioms LocalStar.Rootless.cnnaADM_energy_scale
#print axioms LocalStar.Rootless.cnnaADMShiftedStep
#print axioms LocalStar.Rootless.cnnaADM_shifted_link_boundary
