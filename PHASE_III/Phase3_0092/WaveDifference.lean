import Phase3_0092.WaveCore

open CSR CRing TField TOField
namespace LocalStar.Rootless
open PolyId

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def C : PE := PE.var TreeN.two
private def D : PE := PE.var (TreeN.succ TreeN.two)
private def L : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def X : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
private def P : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
private def dx : PE := (A*X+B*P) + -(C*X+D*P)
private def dp : PE := (A*P+ -(L*B*X)) + -(C*P+ -(L*D*X))
private def factor : PE := (A+ -C)*(A+ -C) + L*((B+ -D)*(B+ -D))
private theorem differenceCert :
    polyCheck (dp*dp+L*(dx*dx)) (factor*(P*P+L*(X*X))) = true := by decide +kernel

theorem p3cp_wave_mode_difference_energy (k l rate x p : QStar) :
    let u := cnnaWaveMode k rate x p
    let v := cnnaWaveMode l rate x p
    let a := cnnaWaveA k rate + -cnnaWaveA l rate
    let b := cnnaWaveB k rate + -cnnaWaveB l rate
    (u.2 + -v.2)*(u.2 + -v.2) + rate*((u.1 + -v.1)*(u.1 + -v.1)) =
      (a*a+rate*(b*b))*(p*p+rate*(x*x)) :=
  polyCheck_sound (lookup [cnnaWaveA k rate,cnnaWaveB k rate,cnnaWaveA l rate,cnnaWaveB l rate,rate,x,p]) differenceCert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cp_wave_mode_difference_energy
