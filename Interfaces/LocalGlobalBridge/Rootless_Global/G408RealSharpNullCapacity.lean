import Rootless_Global.G407RealCylinderBudgets

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaReal_square_close_zero (x : TreeR QStar) (k : TreeN)
    (h : x*x ≤ TreeR.ofQ (eps (K := QStar) (k+k))) : TreeR.RClose x 𝟘 (eps k) := by
  rw [eps_add,TreeR.ofQ_mul] at h
  have hp : (𝟘 : TreeR QStar) < TreeR.ofQ (eps (K := QStar) k) :=
    TreeR.ofQ_lt_ofQ (eps_pos k)
  obtain ⟨hu,hl⟩ := omegaReal_square_le_two_sided x _ hp h
  constructor
  · rw [zero_add]
    exact hu
  · have hh := TreeR.add_le_add_left x hl
    rw [add_neg_cancel] at hh
    exact hh

theorem omegaSelectedRealNull_mean_converges (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (root : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hn : OmegaSelectedRealMeanSquareNull root q U) :
    TreeR.ConvergesTo (fun n => omegaRealCylinderMean q n
      (fun w => U (omegaSelectedWordNode TreeN.zero root w))) 𝟘 := by
  intro k
  obtain ⟨N,hN⟩ := hn (k+k)
  refine ⟨N,?_⟩
  intro n hn
  exact omegaReal_square_close_zero _ k (TreeR.le_trans
    (omegaRealCylinderMean_square_le q n hq _) (hN n hn))

theorem omegaRealNull_root_square_budget (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) < natCast q + -𝟙)
    (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hnull : OmegaSelectedRealMeanSquareNull root q U)
    (M : QStar) (hM : 𝟘 ≤ M)
    (hlocal : ∀ n, omegaRealEnergyOn U (omegaSectorWindowEdges q TreeN.zero root TreeN.zero n) ≤ TreeR.ofQ M) :
    U root * U root ≤ TreeR.ofQ (inv (natCast q + -𝟙) * M) := by
  have hm := omegaSelectedRealNull_mean_converges q hq root U hnull
  have hd := TreeR.converges_add (omegaRealConverges_constant (U root)) (TreeR.converges_neg hm)
  rw [neg_zero,add_zero] at hd
  apply omegaConverges_le_of_pointwise _ _ _ _ (TreeR.converges_mul hd hd) (omegaRealConverges_constant _)
  intro n
  have h := omegaRealCylinder_rootMean_local_bound q hq root U n
  have h1 := TreeR.mul_le_mul_of_nonneg_left
    (TreeR.ofQ_le_ofQ (omegaSectorWindowWeight_nonneg q hq TreeN.zero n)) (hlocal n)
  have hw := omegaSectorWindowWeight_bound q hq hp TreeN.zero n
  have hz : omegaSectorCylinderWeight q TreeN.zero = 𝟙 := inv_one
  rw [hz,one_mul] at hw
  have h2 := TreeR.ofQ_le_ofQ (mul_le_mul_of_nonneg_right hM hw)
  rw [TreeR.ofQ_mul] at h2
  exact TreeR.le_trans h (TreeR.le_trans h1 h2)

theorem omegaRealNull_root_capacity (q : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) < natCast q + -𝟙)
    (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hnull : OmegaSelectedRealMeanSquareNull root q U)
    (M : QStar) (hM : 𝟘 ≤ M)
    (hlocal : ∀ n, omegaRealEnergyOn U (omegaSectorWindowEdges q TreeN.zero root TreeN.zero n) ≤ TreeR.ofQ M) :
    TreeR.ofQ (natCast q + -𝟙) * (U root * U root) ≤ TreeR.ofQ M := by
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (le_of_lt hp))
    (omegaRealNull_root_square_budget q hq hp root U hnull M hM hlocal)
  have he : (natCast q + -(𝟙 : QStar)) * (inv (natCast q + -𝟙) * M) = M := by
    rw [← mul_assoc,mul_inv_self (ne_zero_of_pos hp),one_mul]
  rw [← TreeR.ofQ_mul,he] at h
  exact h

end Rootless
end LocalStar
