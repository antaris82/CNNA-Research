import Rootless_Global.G316ScalarTrackedLifting

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaGeneralFourEps_shift (k : TreeN) :
    omegaGeneralTwo * eps (K := QStar) (TreeN.succ (TreeN.succ k)) +
      omegaGeneralTwo * eps (K := QStar) (TreeN.succ (TreeN.succ k)) = eps (K := QStar) k := by
  unfold omegaGeneralTwo
  rw [right_distrib, one_mul, eps_succ_add, eps_succ_add]

def omegaTrackedSumModulus (T S : OmegaTrackedRationalEnergyData) (k : TreeN) : TreeN :=
  TreeN.maxN (T.modulus (TreeN.succ (TreeN.succ k)))
    (S.modulus (TreeN.succ (TreeN.succ k)))

theorem omegaTrackedSum_cauchy (T S : OmegaTrackedRationalEnergyData) :
    OmegaGeneralEnergyCauchy (fun n v => T.potential n v + S.potential n v)
      (omegaTrackedSumModulus T S) := by
  intro k n m hn hm F hF
  let j := TreeN.succ (TreeN.succ k)
  have hnT : TreeN.PathLE (T.modulus j) n :=
    TreeN.le_trans (TreeN.le_maxN_left _ _) hn
  have hmT : TreeN.PathLE (T.modulus j) m :=
    TreeN.le_trans (TreeN.le_maxN_left _ _) hm
  have hnS : TreeN.PathLE (S.modulus j) n :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) hn
  have hmS : TreeN.PathLE (S.modulus j) m :=
    TreeN.le_trans (TreeN.le_maxN_right _ _) hm
  have hf : (fun v => (T.potential n v + S.potential n v) +
      -(T.potential m v + S.potential m v)) =
      (fun v => (T.potential n v + -T.potential m v) +
        (S.potential n v + -S.potential m v)) := by
    funext v
    rw [neg_add, add_add_add_comm]
  change omegaEnergyOn TreeN.zero _ F ≤ eps (K := QStar) k
  rw [hf]
  have ht := omegaGeneral_energyOn_triangle
    (fun v => T.potential n v + -T.potential m v)
    (fun v => S.potential n v + -S.potential m v) F
  have hb := add_le_add
    (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (T.cauchy j n m hnT hmT F hF))
    (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (S.cauchy j n m hnS hmS F hF))
  have h := le_trans ht hb
  rw [omegaGeneralFourEps_shift k] at h
  exact h

theorem omegaTrackedSum_bounded (T S : OmegaTrackedRationalEnergyData) (n : TreeN) :
    omegaBoundedEnergy TreeN.zero (fun v => T.potential n v + S.potential n v) := by
  obtain ⟨ET, hET⟩ := T.bounded n
  obtain ⟨ES, hES⟩ := S.bounded n
  refine ⟨omegaGeneralTwo * ET + omegaGeneralTwo * ES, ?_⟩
  intro F hF
  exact le_trans (omegaGeneral_energyOn_triangle (T.potential n) (S.potential n) F)
    (add_le_add (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (hET F hF))
      (mul_le_mul_of_nonneg_left omegaGeneralTwo_nonneg (hES F hF)))

def omegaTrackedSum (T S : OmegaTrackedRationalEnergyData) : OmegaTrackedRationalEnergyData where
  potential := fun n v => T.potential n v + S.potential n v
  modulus := omegaTrackedSumModulus T S
  cauchy := omegaTrackedSum_cauchy T S
  bounded := omegaTrackedSum_bounded T S

theorem omegaTrackedSum_limit (T S : OmegaTrackedRationalEnergyData) (a : OmegaNode TreeN.zero) :
    omegaTrackedRationalLimit (omegaTrackedSum T S) a =
      omegaPinnedRealAdd (omegaTrackedRationalLimit T a) (omegaTrackedRationalLimit S a) := by
  apply omegaPinnedReal_ext
  intro v
  have hT := omegaGeneralLimitPotential_converges T.potential T.modulus T.cauchy a v
  have hS := omegaGeneralLimitPotential_converges S.potential S.modulus S.cauchy a v
  have hsum := TreeR.converges_add hT hS
  have hnew := omegaGeneralLimitPotential_converges (omegaTrackedSum T S).potential
    (omegaTrackedSum T S).modulus (omegaTrackedSum T S).cauchy a v
  have hf : (fun n => TreeR.ofQ ((T.potential n v + S.potential n v) +
        -(T.potential n a + S.potential n a))) =
      (fun n => TreeR.ofQ (T.potential n v + -T.potential n a) +
        TreeR.ofQ (S.potential n v + -S.potential n a)) := by
    funext n
    rw [neg_add, add_add_add_comm, TreeR.ofQ_add]
  change TreeR.ConvergesTo (fun n => TreeR.ofQ ((T.potential n v + S.potential n v) +
    -(T.potential n a + S.potential n a))) _ at hnew
  rw [hf] at hnew
  exact TreeR.limit_unique hnew hsum

end Rootless
end LocalStar
