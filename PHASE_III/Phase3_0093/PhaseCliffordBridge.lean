import Phase3_0092.WaveCore

open CSR CRing TField

namespace LocalStar.Rootless

open Energy FTree Ground

def cnnaPhaseSignedPair (q : TreeN) (u v : R186DiracCore q) : QStar :=
    omegaHaarWeightedPair u.1 v.1 + -omegaHaarFiniteEnergyPair u.2 v.2

theorem cnnaPhaseBoost_skew (q : TreeN) (u v : R186DiracCore q) :
    cnnaPhaseSignedPair q (r186Dirac q u) v + cnnaPhaseSignedPair q u (r186Dirac q v) = 𝟘 := by
    change (omegaHaarWeightedPair (omegaHaarSpectralPot u.2) v.1 +
        -omegaHaarFiniteEnergyPair (r181MeanFreePot u.1) v.2) +
        (omegaHaarWeightedPair u.1 (omegaHaarSpectralPot v.2) +
        -omegaHaarFiniteEnergyPair u.2 (r181MeanFreePot v.1)) = 𝟘
    rw [r186Energy_meanFree_left, r186Energy_meanFree_right, ← omegaHaarSpectralPot_symmetric u.1 v.2]
    change (omegaHaarFiniteEnergyPair u.2 v.1 + -omegaHaarFiniteEnergyPair u.1 v.2) +
        (omegaHaarFiniteEnergyPair u.1 v.2 + -omegaHaarFiniteEnergyPair u.2 v.1) = 𝟘
    rw [← add_assoc, add_assoc (omegaHaarFiniteEnergyPair u.2 v.1),
        neg_add_cancel, add_zero, add_neg_cancel]

theorem cnnaPhaseMixed_anticommute (q : TreeN) (u : R186DiracCore q) :
    let a := r186Dirac q (cnnaWaveGenerator q u)
    let b := cnnaWaveGenerator q (r186Dirac q u)
    FinPot.Eqv (a.1.add b.1) FinPot.zero ∧ FinPot.Eqv (a.2.add b.2) FinPot.zero := by
    constructor
    · intro w
      change (omegaHaarSpectralPot (r181MeanFreePot u.1)).fn w +
        (omegaHaarSpectralPot (r181MeanFreePot u.1).neg).fn w = 𝟘
      rw [omegaHaarSpectralPot_neg (r181MeanFreePot u.1) w]
      exact add_neg_cancel _
    · intro w
      change (r181MeanFreePot (omegaHaarSpectralPot u.2.neg)).fn w +
        (r181MeanFreePot (omegaHaarSpectralPot u.2)).fn w = 𝟘
      rw [r186MeanFree_spectral u.2.neg w, r186MeanFree_spectral u.2 w, omegaHaarSpectralPot_neg u.2 w]
      exact neg_add_cancel _

theorem cnnaPhaseMixed_bracket (q : TreeN) (u : R186DiracCore q) :
    let a := r186Dirac q (cnnaWaveGenerator q u)
    let b := cnnaWaveGenerator q (r186Dirac q u)
    FinPot.Eqv (a.1.sub b.1) ((omegaHaarSpectralPot u.1).smul (𝟙+𝟙)) ∧
        FinPot.Eqv (a.2.sub b.2) ((omegaHaarSpectralPot u.2).smul (-(𝟙+𝟙))) := by
    constructor
    · intro w
      change (omegaHaarSpectralPot (r181MeanFreePot u.1)).fn w +
        -(omegaHaarSpectralPot (r181MeanFreePot u.1).neg).fn w = (𝟙+𝟙)*(omegaHaarSpectralPot u.1).fn w
      rw [omegaHaarSpectralPot_neg (r181MeanFreePot u.1) w]
      change (omegaHaarSpectralPot (r181MeanFreePot u.1)).fn w +
        -(-(omegaHaarSpectralPot (r181MeanFreePot u.1)).fn w) = (𝟙+𝟙)*(omegaHaarSpectralPot u.1).fn w
      rw [r186Spectral_meanFree u.1 w, neg_neg, right_distrib, one_mul]
    · intro w
      change (r181MeanFreePot (omegaHaarSpectralPot u.2.neg)).fn w +
        -(r181MeanFreePot (omegaHaarSpectralPot u.2)).fn w = -(𝟙+𝟙)*(omegaHaarSpectralPot u.2).fn w
      rw [r186MeanFree_spectral u.2.neg w, r186MeanFree_spectral u.2 w, omegaHaarSpectralPot_neg u.2 w,
        neg_mul, right_distrib, one_mul, neg_add]
      rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnnaPhaseSignedPair
#print axioms LocalStar.Rootless.cnnaPhaseBoost_skew
#print axioms LocalStar.Rootless.cnnaPhaseMixed_anticommute
#print axioms LocalStar.Rootless.cnnaPhaseMixed_bracket
