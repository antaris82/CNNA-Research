import Phase3_0092.WaveDifference

open CSR CRing TField TOField
namespace LocalStar.Rootless
open PolyId

private def K : PE := PE.var TreeN.zero
private def L : PE := PE.var TreeN.one
private def R : PE := PE.var TreeN.two
private def dk : PE := PE.one + K*K*R
private def dl : PE := PE.one + L*L*R
private def da : PE := dl*(PE.one + -(K*K*R)) + -(dk*(PE.one + -(L*L*R)))
private def db : PE := dl*(K+K) + -(dk*(L+L))
private def diff : PE := K + -L
private def four : PE := (PE.one+PE.one)*(PE.one+PE.one)
private theorem closedCert :
    polyCheck (da*da+R*(db*db)) ((dk*dl)*(four*R*(diff*diff))) = true := by decide +kernel

private theorem scaledSub (d e a c : QStar) :
    (d*e)*(a + -c) = e*(d*a) + -(d*(e*c)) := by
  rw [left_distrib,mul_neg,mul_assoc d e c,mul_comm d e,mul_assoc e d a]

private theorem scaledSquare (t x y r : QStar) :
    (t*t)*(x*x+r*(y*y)) = (t*x)*(t*x)+r*((t*y)*(t*y)) := by
  rw [left_distrib]
  simp only [mul_comm,mul_left_comm]

private theorem scaleCancel (d a : QStar) (h : d ≠ 𝟘) : d*(a*inv d) = a := by
  rw [mul_left_comm,TField.mul_inv_cancel' h,mul_one]

theorem p3cq_wave_difference_factor (k l r : QStar)
    (hk : 𝟙+k*k*r ≠ 𝟘) (hl : 𝟙+l*l*r ≠ 𝟘) :
    let x := cnnaWaveA k r + -cnnaWaveA l r
    let y := cnnaWaveB k r + -cnnaWaveB l r
    let t := (𝟙+k*k*r)*(𝟙+l*l*r)
    t*(x*x+r*(y*y)) = ((𝟙+𝟙)*(𝟙+𝟙))*r*((k + -l)*(k + -l)) := by
  dsimp only
  let d := (𝟙 : QStar)+k*k*r
  let e := (𝟙 : QStar)+l*l*r
  let t := d*e
  let x := cnnaWaveA k r + -cnnaWaveA l r
  let y := cnnaWaveB k r + -cnnaWaveB l r
  let c := ((𝟙+𝟙)*(𝟙+𝟙))*r*((k + -l)*(k + -l))
  change t*(x*x+r*(y*y)) = c
  have ht : t ≠ 𝟘 := TField.mul_ne_zero' hk hl
  have hx : t*x = e*(𝟙 + -(k*k*r)) + -(d*(𝟙 + -(l*l*r))) := by
    change (d*e)*(cnnaWaveA k r + -cnnaWaveA l r) = _
    rw [scaledSub]
    change e*(d*((𝟙 + -(k*k*r))*inv d)) + -(d*(e*((𝟙 + -(l*l*r))*inv e))) = _
    rw [scaleCancel d _ hk,scaleCancel e _ hl]
  have hy : t*y = e*(k+k) + -(d*(l+l)) := by
    change (d*e)*(cnnaWaveB k r + -cnnaWaveB l r) = _
    rw [scaledSub]
    change e*(d*((k+k)*inv d)) + -(d*(e*((l+l)*inv e))) = _
    rw [scaleCancel d _ hk,scaleCancel e _ hl]
  apply TField.mul_left_cancel' ht
  rw [← mul_assoc t t (x*x+r*(y*y)),scaledSquare t x y r,hx,hy]
  exact polyCheck_sound (lookup [k,l,r]) closedCert

private def dd : PE := PE.one + (K+K)*(K+K)*R
private def de : PE := PE.one + K*K*R
private def an : PE := PE.one + -(K*K*R)
private def bn : PE := K+K
private def aw : PE := PE.one + -((K+K)*(K+K)*R)
private def bw : PE := (K+K)+(K+K)
private def dx2 : PE := (de*de)*aw + -(dd*(an*an + -(R*(bn*bn))))
private def dy2 : PE := (de*de)*bw + -(dd*(an*bn+an*bn))
private def s2 : PE := K*K*R
private def x1 : PE := (PE.one+PE.one)*(s2*s2)*((PE.one+PE.one) + -s2)
private def y1 : PE := K*s2*((four+PE.one)*s2 + -PE.one)
private theorem doublingX : polyCheck dx2 (four*x1) = true := by decide +kernel
private theorem doublingY : polyCheck dy2 (four*y1) = true := by decide +kernel
private theorem scaleProduct (e a b : QStar) : (e*e)*(a*b) = (e*a)*(e*b) := by
  simp only [mul_comm,mul_left_comm]

private theorem scaleDoubleA (e a b r : QStar) :
    (e*e)*(a*a + -(r*(b*b))) = (e*a)*(e*a) + -(r*((e*b)*(e*b))) := by
  rw [left_distrib,mul_neg,scaleProduct e a a,mul_left_comm (e*e) r,scaleProduct e b b]

private theorem scaleDoubleB (e a b : QStar) :
    (e*e)*(a*b+a*b) = (e*a)*(e*b)+(e*a)*(e*b) := by
  rw [left_distrib,scaleProduct e a b]
private theorem doublingCore : polyCheck (x1*x1+R*(y1*y1)) ((dd*(de*de))*(s2*s2*s2)) = true := by decide +kernel
theorem p3cq_wave_doubling_factor (k r : QStar)
    (hk : 𝟙+k*k*r ≠ 𝟘) (hh : 𝟙+(k+k)*(k+k)*r ≠ 𝟘) :
    let a := cnnaWaveA k r
    let b := cnnaWaveB k r
    let x := cnnaWaveA (k+k) r + -(a*a + -(r*(b*b)))
    let y := cnnaWaveB (k+k) r + -(a*b+a*b)
    let t := (𝟙+(k+k)*(k+k)*r)*((𝟙+k*k*r)*(𝟙+k*k*r))
    let s := k*k*r
    t*(x*x+r*(y*y)) = (((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+𝟙)*(𝟙+𝟙)))*(s*s*s) := by
  dsimp only
  let e := (𝟙 : QStar)+k*k*r
  let d := (𝟙 : QStar)+(k+k)*(k+k)*r
  let t := d*(e*e)
  let a := cnnaWaveA k r
  let b := cnnaWaveB k r
  let x := cnnaWaveA (k+k) r + -(a*a + -(r*(b*b)))
  let y := cnnaWaveB (k+k) r + -(a*b+a*b)
  let s := k*k*r
  let c := (((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+𝟙)*(𝟙+𝟙)))*(s*s*s)
  change t*(x*x+r*(y*y)) = c
  have ht : t ≠ 𝟘 := TField.mul_ne_zero' hh (TField.mul_ne_zero' hk hk)
  have ha : e*a = 𝟙 + -(k*k*r) := scaleCancel e _ hk
  have hb : e*b = k+k := scaleCancel e _ hk
  have hA : (e*e)*(a*a + -(r*(b*b))) =
      (𝟙 + -(k*k*r))*(𝟙 + -(k*k*r)) + -(r*((k+k)*(k+k))) := by
    rw [scaleDoubleA,ha,hb]
  have hB : (e*e)*(a*b+a*b) =
      (𝟙 + -(k*k*r))*(k+k)+(𝟙 + -(k*k*r))*(k+k) := by
    rw [scaleDoubleB,ha,hb]
  have hwa : d*cnnaWaveA (k+k) r = 𝟙 + -((k+k)*(k+k)*r) := scaleCancel d _ hh
  have hwb : d*cnnaWaveB (k+k) r = (k+k)+(k+k) := scaleCancel d _ hh
  have hx : t*x = (e*e)*(𝟙 + -((k+k)*(k+k)*r)) +
      -(d*((𝟙 + -(k*k*r))*(𝟙 + -(k*k*r)) + -(r*((k+k)*(k+k))))) := by
    change (d*(e*e))*(cnnaWaveA (k+k) r + -(a*a + -(r*(b*b)))) = _
    rw [scaledSub,hwa,hA]
  have hy : t*y = (e*e)*((k+k)+(k+k)) +
      -(d*((𝟙 + -(k*k*r))*(k+k)+(𝟙 + -(k*k*r))*(k+k))) := by
    change (d*(e*e))*(cnnaWaveB (k+k) r + -(a*b+a*b)) = _
    rw [scaledSub,hwb,hB]
  apply TField.mul_left_cancel' ht
  rw [← mul_assoc t t (x*x+r*(y*y)),scaledSquare t x y r,hx,hy]
  let ρ : TreeN → QStar := lookup [k,𝟘,r]
  change PE.eval ρ dx2 * PE.eval ρ dx2 + PE.eval ρ R * (PE.eval ρ dy2 * PE.eval ρ dy2) =
    PE.eval ρ (dd*(de*de)) * (PE.eval ρ (four*four) * PE.eval ρ (s2*s2*s2))
  rw [polyCheck_sound ρ doublingX,polyCheck_sound ρ doublingY]
  change (PE.eval ρ four * PE.eval ρ x1) * (PE.eval ρ four * PE.eval ρ x1) +
      PE.eval ρ R * ((PE.eval ρ four * PE.eval ρ y1) * (PE.eval ρ four * PE.eval ρ y1)) = _
  rw [← scaledSquare (PE.eval ρ four) (PE.eval ρ x1) (PE.eval ρ y1) (PE.eval ρ R)]
  change (PE.eval ρ four * PE.eval ρ four) * PE.eval ρ (x1*x1+R*(y1*y1)) = _
  rw [polyCheck_sound ρ doublingCore]
  change (PE.eval ρ four * PE.eval ρ four) * (PE.eval ρ (dd*(de*de)) * PE.eval ρ (s2*s2*s2)) =
    PE.eval ρ (dd*(de*de)) * ((PE.eval ρ four * PE.eval ρ four) * PE.eval ρ (s2*s2*s2))
  exact mul_left_comm _ _ _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cq_wave_difference_factor
#print axioms LocalStar.Rootless.p3cq_wave_doubling_factor
