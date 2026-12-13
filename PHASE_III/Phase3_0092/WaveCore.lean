import Rootless_Global.G719HaarDiracCore
import Rootless_Global.G721HaarImplicitDynamics
import LocalStar.PolyIdentity

open CSR CRing TField TOField
namespace LocalStar.Rootless

open Energy FTree Ground PolyId

def cnnaWaveGenerator (q : TreeN) (u : R186DiracCore q) : R186DiracCore q :=
    r186Dirac q (r186DiracGrading q u)

theorem cnnaWaveGenerator_skew (q : TreeN) (u v : R186DiracCore q) :
    r186DiracPair q (cnnaWaveGenerator q u) v + r186DiracPair q u (cnnaWaveGenerator q v) = 𝟘 := by
    change (omegaHaarWeightedPair (omegaHaarSpectralPot u.2.neg) v.1 +
        omegaHaarFiniteEnergyPair (r181MeanFreePot u.1) v.2) +
        (omegaHaarWeightedPair u.1 (omegaHaarSpectralPot v.2.neg) +
        omegaHaarFiniteEnergyPair u.2 (r181MeanFreePot v.1)) = 𝟘
    rw [omegaHaarWeightedPair_congr (omegaHaarSpectralPot_neg u.2) (FinPot.Eqv.refl v.1),
        omegaHaarWeightedPair_congr (FinPot.Eqv.refl u.1) (omegaHaarSpectralPot_neg v.2),
        omegaHaarWeightedPair_neg_left, omegaHaarWeightedPair_comm u.1 (omegaHaarSpectralPot v.2).neg,
        omegaHaarWeightedPair_neg_left, r186Energy_meanFree_left, r186Energy_meanFree_right,
        omegaHaarWeightedPair_comm (omegaHaarSpectralPot v.2) u.1]
    rw [← omegaHaarSpectralPot_symmetric u.1 v.2]
    change (-omegaHaarFiniteEnergyPair u.2 v.1 + omegaHaarFiniteEnergyPair u.1 v.2) +
        (-omegaHaarFiniteEnergyPair u.1 v.2 + omegaHaarFiniteEnergyPair u.2 v.1) = 𝟘
    rw [← add_assoc, add_assoc (-omegaHaarFiniteEnergyPair u.2 v.1),
        add_neg_cancel, add_zero, neg_add_cancel]

theorem cnnaWaveGenerator_square (q : TreeN) (u : R186DiracCore q) :
    FinPot.Eqv (cnnaWaveGenerator q (cnnaWaveGenerator q u)).1 (omegaHaarSpectralPot u.1).neg ∧
    FinPot.Eqv (cnnaWaveGenerator q (cnnaWaveGenerator q u)).2 (omegaHaarSpectralPot u.2).neg := by
    constructor
    · intro w
      change (omegaHaarSpectralPot (r181MeanFreePot u.1).neg).fn w = -(omegaHaarSpectralPot u.1).fn w
      rw [omegaHaarSpectralPot_neg (r181MeanFreePot u.1) w]
      exact congrArg (fun a : QStar => -a) (r186Spectral_meanFree u.1 w)
    · intro w
      change (r181MeanFreePot (omegaHaarSpectralPot u.2.neg)).fn w = -(omegaHaarSpectralPot u.2).fn w
      exact (r186MeanFree_spectral u.2.neg w).trans (omegaHaarSpectralPot_neg u.2 w)

def cnnaWaveA (k rate : QStar) : QStar := (𝟙 + -(k*k*rate)) * inv (𝟙+k*k*rate)
def cnnaWaveB (k rate : QStar) : QStar := (k+k) * inv (𝟙+k*k*rate)

private def K : PE := PE.var TreeN.zero
private def L : PE := PE.var TreeN.one
private def S : PE := K*K*L
private def Am : PE := PE.one + -S
private def Ap : PE := PE.one + S

private theorem numeratorCert :
    polyCheck (Am*Am + L*((K+K)*(K+K))) (Ap*Ap) = true := by decide +kernel

private theorem scaleMul (a b r : QStar) : (a*r)*(b*r) = (a*b)*(r*r) := by
    rw [← mul_assoc, mul_right_comm a r b, mul_assoc (a*b)]

theorem cnnaWaveCayley_unit (k rate : QStar) (h : 𝟙+k*k*rate ≠ 𝟘) :
    cnnaWaveA k rate * cnnaWaveA k rate + rate*(cnnaWaveB k rate * cnnaWaveB k rate) = 𝟙 := by
    let s := k*k*rate
    let R := inv (𝟙+s)
    have hn : (𝟙 + -s)*(𝟙 + -s) + rate*((k+k)*(k+k)) = (𝟙+s)*(𝟙+s) :=
        polyCheck_sound (lookup [k,rate]) numeratorCert
    change ((𝟙 + -s)*R)*((𝟙 + -s)*R) + rate*(((k+k)*R)*((k+k)*R)) = 𝟙
    rw [scaleMul, scaleMul, ← mul_assoc rate, ← right_distrib, hn, ← scaleMul,
        TField.mul_inv_cancel' h, one_mul]

theorem cnnaWaveCayley_Haar_unit (k : QStar) (q n : TreeN)
    (hk : 𝟘 ≤ k*k) (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    cnnaWaveA k (omegaHaarDepthRate q n) * cnnaWaveA k (omegaHaarDepthRate q n) +
        omegaHaarDepthRate q n * (cnnaWaveB k (omegaHaarDepthRate q n) * cnnaWaveB k (omegaHaarDepthRate q n)) = 𝟙 :=
    cnnaWaveCayley_unit k _ (ne_zero_of_pos (r186ImplicitDen_pos (k*k) q n hk hq hp))

def cnnaWaveMode (k rate x p : QStar) : QStar × QStar :=
    let a := cnnaWaveA k rate
    let b := cnnaWaveB k rate
    (a*x + b*p, a*p + -(rate*b*x))

private def A : PE := PE.var TreeN.zero
private def B : PE := PE.var TreeN.one
private def V : PE := PE.var TreeN.two
private def X : PE := PE.var (TreeN.succ TreeN.two)
private def P : PE := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def Y : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
private def R : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))
private def xx : PE := A*X+B*P
private def pp : PE := A*P+ -(V*B*X)
private def yy : PE := A*Y+B*R
private def rr : PE := A*R+ -(V*B*Y)
private def factor : PE := A*A + V*(B*B)

private theorem modeEnergyCert :
    polyCheck (pp*pp+V*(xx*xx)) (factor*(P*P+V*(X*X))) = true := by decide +kernel

private theorem modeSymplecticCert :
    polyCheck (xx*rr + -(yy*pp)) (factor*(X*R + -(Y*P))) = true := by decide +kernel

theorem cnnaWaveMode_energy (k rate x p : QStar) (h : 𝟙+k*k*rate ≠ 𝟘) :
    let z := cnnaWaveMode k rate x p
    z.2*z.2 + rate*(z.1*z.1) = p*p + rate*(x*x) := by
    have e : let z := cnnaWaveMode k rate x p
      z.2*z.2 + rate*(z.1*z.1) =
        (cnnaWaveA k rate * cnnaWaveA k rate + rate*(cnnaWaveB k rate * cnnaWaveB k rate))*(p*p+rate*(x*x)) :=
        polyCheck_sound (lookup [cnnaWaveA k rate,cnnaWaveB k rate,rate,x,p]) modeEnergyCert
    rw [cnnaWaveCayley_unit k rate h, one_mul] at e
    exact e

theorem cnnaWaveMode_symplectic (k rate x p y r : QStar) (h : 𝟙+k*k*rate ≠ 𝟘) :
    let u := cnnaWaveMode k rate x p
    let v := cnnaWaveMode k rate y r
    u.1*v.2 + -(v.1*u.2) = x*r + -(y*p) := by
    have e : let u := cnnaWaveMode k rate x p
      let v := cnnaWaveMode k rate y r
      u.1*v.2 + -(v.1*u.2) =
        (cnnaWaveA k rate * cnnaWaveA k rate + rate*(cnnaWaveB k rate * cnnaWaveB k rate))*(x*r+ -(y*p)) :=
        polyCheck_sound (lookup [cnnaWaveA k rate,cnnaWaveB k rate,rate,x,p,y,r]) modeSymplecticCert
    rw [cnnaWaveCayley_unit k rate h, one_mul] at e
    exact e

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaWaveGenerator
#print axioms LocalStar.Rootless.cnnaWaveGenerator_skew
#print axioms LocalStar.Rootless.cnnaWaveGenerator_square
#print axioms LocalStar.Rootless.cnnaWaveA
#print axioms LocalStar.Rootless.cnnaWaveB
#print axioms LocalStar.Rootless.cnnaWaveCayley_unit
#print axioms LocalStar.Rootless.cnnaWaveCayley_Haar_unit
#print axioms LocalStar.Rootless.cnnaWaveMode
#print axioms LocalStar.Rootless.cnnaWaveMode_energy
#print axioms LocalStar.Rootless.cnnaWaveMode_symplectic
