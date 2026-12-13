import Phase3_0092.WaveCore

open CSR CRing TField
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3cq_wave_diagonal_commutes (q : TreeN) (s : TreeN → QStar) (u : R186DiracCore q) :
    FinPot.Eqv (cnnaWaveGenerator q (r186DiracDiagonal q s u)).1
      (r186DiracDiagonal q s (cnnaWaveGenerator q u)).1 ∧
    FinPot.Eqv (cnnaWaveGenerator q (r186DiracDiagonal q s u)).2
      (r186DiracDiagonal q s (cnnaWaveGenerator q u)).2 := by
  constructor
  · intro w
    change omegaHaarWordRate q w * -(s (Word.depth w)*u.2.fn w) =
      s (Word.depth w)*(omegaHaarWordRate q w * -u.2.fn w)
    rw [← mul_neg (s (Word.depth w)) (u.2.fn w),mul_left_comm (omegaHaarWordRate q w)]
  · exact (r186Dirac_diagonal_commutes q s u).2

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cq_wave_diagonal_commutes
