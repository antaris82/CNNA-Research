import Rootless_Global.G15FiniteVariance
import Rootless_Global.G14RationalMidpoint

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless


theorem omegaBalancedCenter_unique {α : Type} (L : List α)
    (hne : ∃ c, InL c L) (a : α → QStar) (m z : QStar)
    (hbalance : sumL L (fun c => m + -a c) = 𝟘)
    (hopt : sumL L (fun c => (z + -a c) * (z + -a c)) ≤
      sumL L (fun c => (m + -a c) * (m + -a c))) :
    z = m := by
  have hmopt := omegaFiniteVariance_min L a m (omegaFiniteMean L a) hbalance
  have hm := omegaFiniteMean_unique L hne a m hmopt
  have hzopt := TOField.le_trans hopt hmopt
  have hz := omegaFiniteMean_unique L hne a z hzopt
  exact hz.trans hm.symm

theorem omegaSquareDifference_symm (a b : QStar) :
    (a + -b) * (a + -b) = (b + -a) * (b + -a) := by
  rw [← CRing.neg_sub' a b, neg_mul_neg]

theorem omegaRationalMidpoint_balance (a b : QStar) :
    (omegaRationalMidpoint a b + -a) +
      (omegaRationalMidpoint a b + -b) = 𝟘 := by
  let m := omegaRationalMidpoint a b
  change (m + -a) + (m + -b) = 𝟘
  rw [← CRing.neg_sub' m a, omegaRationalMidpoint_left,
    neg_neg, omegaRationalMidpoint_right, add_neg_cancel]

theorem omegaRationalMidpoint_unique (a b z : QStar)
    (hopt : (a + -z) * (a + -z) + (z + -b) * (z + -b) ≤
      (a + -omegaRationalMidpoint a b) *
        (a + -omegaRationalMidpoint a b) +
      (omegaRationalMidpoint a b + -b) *
        (omegaRationalMidpoint a b + -b)) :
    z = omegaRationalMidpoint a b := by
  let m := omegaRationalMidpoint a b
  have hbal : sumL [a, b] (fun c : QStar => m + -c) = 𝟘 := by
    change (m + -a) + ((m + -b) + 𝟘) = 𝟘
    rw [add_zero]
    exact omegaRationalMidpoint_balance a b
  have hopt' : sumL [a, b] (fun c : QStar => (z + -c) * (z + -c)) ≤
      sumL [a, b] (fun c : QStar => (m + -c) * (m + -c)) := by
    change (z + -a) * (z + -a) +
      ((z + -b) * (z + -b) + 𝟘) ≤
      (m + -a) * (m + -a) +
        ((m + -b) * (m + -b) + 𝟘)
    simp only [add_zero]
    rw [← omegaSquareDifference_symm a z,
      ← omegaSquareDifference_symm a m]
    exact hopt
  exact omegaBalancedCenter_unique [a, b] ⟨a, Or.inl rfl⟩
    (fun x : QStar => x) m z hbal hopt'

end Rootless
end LocalStar
