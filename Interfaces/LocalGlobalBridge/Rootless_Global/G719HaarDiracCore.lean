import Rootless_Global.G684HaarPBFiniteOperator
import Rootless_Global.G455HaarFormDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def R186DiracCore (q : TreeN) := FinPot q × FinPot q

def r186Dirac (q : TreeN) (u : R186DiracCore q) : R186DiracCore q :=
  (omegaHaarSpectralPot u.2,r181MeanFreePot u.1)

def r186DiracPair (q : TreeN) (u v : R186DiracCore q) : QStar :=
  omegaHaarWeightedPair u.1 v.1 + omegaHaarFiniteEnergyPair u.2 v.2

theorem r186Spectral_meanFree {q : TreeN} (f : FinPot q) :
    FinPot.Eqv (omegaHaarSpectralPot (r181MeanFreePot f)) (omegaHaarSpectralPot f) := by
  intro w
  cases w with
  | nil => change (𝟘 : QStar)*𝟘 = 𝟘*f.fn []; rw [zero_mul,zero_mul]
  | cons c w => rfl

theorem r186MeanFree_spectral {q : TreeN} (f : FinPot q) :
    FinPot.Eqv (r181MeanFreePot (omegaHaarSpectralPot f)) (omegaHaarSpectralPot f) := by
  intro w
  cases w with
  | nil => change (𝟘 : QStar) = 𝟘*f.fn []; rw [zero_mul]
  | cons c w => rfl

theorem r186Energy_meanFree_left {q : TreeN} (f g : FinPot q) :
    omegaHaarFiniteEnergyPair (r181MeanFreePot f) g = omegaHaarFiniteEnergyPair f g :=
  omegaHaarWeightedPair_congr (r186Spectral_meanFree f) (FinPot.Eqv.refl g)

theorem r186Energy_meanFree_right {q : TreeN} (f g : FinPot q) :
    omegaHaarFiniteEnergyPair f (r181MeanFreePot g) = omegaHaarFiniteEnergyPair f g := by
  rw [omegaHaarFiniteEnergyPair_comm f _,r186Energy_meanFree_left,omegaHaarFiniteEnergyPair_comm g f]

theorem r186Dirac_square (q : TreeN) (u : R186DiracCore q) :
    FinPot.Eqv (r186Dirac q (r186Dirac q u)).1 (omegaHaarSpectralPot u.1) ∧
    FinPot.Eqv (r186Dirac q (r186Dirac q u)).2 (omegaHaarSpectralPot u.2) :=
  ⟨r186Spectral_meanFree u.1,r186MeanFree_spectral u.2⟩

theorem r186Dirac_symmetric (q : TreeN) (u v : R186DiracCore q) :
    r186DiracPair q (r186Dirac q u) v = r186DiracPair q u (r186Dirac q v) := by
  change omegaHaarWeightedPair (omegaHaarSpectralPot u.2) v.1 + omegaHaarFiniteEnergyPair (r181MeanFreePot u.1) v.2 =
    omegaHaarWeightedPair u.1 (omegaHaarSpectralPot v.2) + omegaHaarFiniteEnergyPair u.2 (r181MeanFreePot v.1)
  rw [r186Energy_meanFree_left,r186Energy_meanFree_right,← omegaHaarSpectralPot_symmetric u.1 v.2]
  exact add_comm _ _

theorem r186DiracPair_nonneg (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (u : R186DiracCore q) : 𝟘 ≤ r186DiracPair q u u := by
  unfold r186DiracPair
  have h := add_le_add (omegaHaarWeightedPair_nonneg hq u.1) (omegaHaarFiniteEnergyPair_nonneg hq hp u.2)
  rw [zero_add] at h
  exact h

def r186DiracGrading (q : TreeN) (u : R186DiracCore q) : R186DiracCore q := (u.1,u.2.neg)

theorem r186Dirac_grading (q : TreeN) (u : R186DiracCore q) :
    FinPot.Eqv (r186Dirac q (r186DiracGrading q u)).1 (r186Dirac q u).1.neg ∧
    FinPot.Eqv (r186Dirac q (r186DiracGrading q u)).2 (r186Dirac q u).2 :=
  ⟨omegaHaarSpectralPot_neg u.2,FinPot.Eqv.refl _⟩

def r186DiracDiagonal (q : TreeN) (s : TreeN → QStar) (u : R186DiracCore q) : R186DiracCore q :=
  (omegaHaarLevelMultiplier s u.1,omegaHaarLevelMultiplier s u.2)

theorem r186Dirac_diagonal_commutes (q : TreeN) (s : TreeN → QStar) (u : R186DiracCore q) :
    FinPot.Eqv (r186Dirac q (r186DiracDiagonal q s u)).1 (r186DiracDiagonal q s (r186Dirac q u)).1 ∧
    FinPot.Eqv (r186Dirac q (r186DiracDiagonal q s u)).2 (r186DiracDiagonal q s (r186Dirac q u)).2 := by
  constructor
  · intro w
    change omegaHaarWordRate q w * (s (Word.depth w)*u.2.fn w) = s (Word.depth w)*(omegaHaarWordRate q w*u.2.fn w)
    exact mul_left_comm _ _ _
  · intro w
    cases w with
    | nil => change (𝟘 : QStar) = s TreeN.zero*𝟘; rw [mul_zero]
    | cons c w => rfl

end Rootless
end LocalStar
