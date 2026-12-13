import Rootless_Global.G501FiniteTraceEnergyContraction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
local notation "q" => TreeN.succ (TreeN.succ b)
local notation "Q" => omegaHaarWeightedForm q hq
local notation "P" => omegaHaarFormNorm q hq hp

include hpos

theorem omegaPrimitiveTrace_formCauchy_of_budgets
    (p : TreeN → FinPot q) (hb : ∀ n, OmegaHaarFiniteBalanced (p n))
    (A : TreeN → OmegaNode TreeN.zero → TreeR QStar)
    (hA : ∀ n, OmegaRealCylinderTraceOf hq root (A n) (Energy.embed Q (p n)))
    (m : TreeN → TreeN)
    (hc : ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE (m k) j → ∀ H,
      omegaRealCylinderPair q H (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A j (omegaSelectedWordNode TreeN.zero root w))
        (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A j (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (epsq k))
    (he : ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE (m k) j → ∀ F, NodupL F →
      omegaRealEnergyOn (fun v => A i v + -A j v) F ≤ TreeR.ofQ (epsq k)) :
    ∀ k i j, TreeN.PathLE (TreeN.maxN (m (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))))) (m (TreeN.succ k))) i →
      TreeN.PathLE (TreeN.maxN (m (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))))) (m (TreeN.succ k))) j →
      (omegaHaarFormNorm q hq hp).sq ((p i).sub (p j)) ≤ epsq k := by
  intro k i j hi hj
  let l := TreeN.succ k
  have hC := omegaRealTrace_distance_of_uniformCylinder hq root (A i) (A j) _ _ (hA i) (hA j) l
    (hc _ i j (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hj))
  rw [Energy.cdist2_embed] at hC
  have hB := TreeR.le_of_ofQ_le hC
  have hE := TreeR.le_of_ofQ_le (omegaHaarFiniteTrace_difference_energy_le b root hq hp hpos (p i) (p j)
    (hb i) (hb j) (A i) (A j) (hA i) (hA j) (TreeR.ofQ (epsq l))
    (he l i j (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hj)))
  change (omegaHaarWeightedForm q hq).sq ((p i).sub (p j)) + omegaHaarFiniteEnergyPair ((p i).sub (p j)) ((p i).sub (p j)) ≤ _
  apply TOField.le_trans (TOField.add_le_add hB hE)
  have h := Energy.two_epsq_le k
  have h0 := Energy.epsq_nonneg' l
  have hs : epsq l ≤ (𝟙 + 𝟙) * epsq l := by
    rw [right_distrib,one_mul]
    exact le_add_of_nonneg_right h0
  exact TOField.le_trans (TOField.add_le_add hs hs) h

def omegaPrimitiveTrace_formMC
    (p : TreeN → FinPot q) (hb : ∀ n, OmegaHaarFiniteBalanced (p n))
    (A : TreeN → OmegaNode TreeN.zero → TreeR QStar)
    (hA : ∀ n, OmegaRealCylinderTraceOf hq root (A n) (Energy.embed Q (p n)))
    (m : TreeN → TreeN)
    (hc : ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE (m k) j → ∀ H,
      omegaRealCylinderPair q H (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A j (omegaSelectedWordNode TreeN.zero root w))
        (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A j (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (epsq k))
    (he : ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE (m k) j → ∀ F, NodupL F →
      omegaRealEnergyOn (fun v => A i v + -A j v) F ≤ TreeR.ofQ (epsq k)) : MC P where
  seq := p
  mod := fun k => TreeN.maxN (m (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))))) (m (TreeN.succ k))
  cauchy := omegaPrimitiveTrace_formCauchy_of_budgets b root hq hp hpos p hb A hA m hc he

theorem omegaPrimitiveTrace_formDomain_of_approximants
    (p : TreeN → FinPot q) (hb : ∀ n, OmegaHaarFiniteBalanced (p n))
    (A : TreeN → OmegaNode TreeN.zero → TreeR QStar) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hA : ∀ n, OmegaRealCylinderTraceOf hq root (A n) (Energy.embed Q (p n)))
    (m : TreeN → TreeN)
    (hc : ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE (m k) j → ∀ H,
      omegaRealCylinderPair q H (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A j (omegaSelectedWordNode TreeN.zero root w))
        (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A j (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (epsq k))
    (he : ∀ k i j, TreeN.PathLE (m k) i → TreeN.PathLE (m k) j → ∀ F, NodupL F →
      omegaRealEnergyOn (fun v => A i v + -A j v) F ≤ TreeR.ofQ (epsq k))
    (hU : ∀ k, ∃ N : TreeN, ∀ n, TreeN.PathLE N n → ∀ H,
      omegaRealCylinderPair q H (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -A n (omegaSelectedWordNode TreeN.zero root w))
        (fun w => U (omegaSelectedWordNode TreeN.zero root w) + -A n (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (epsq k)) :
    ∃ f : OmegaHaarCompletion q hq, OmegaHaarTrackedFormDomain hq hp f ∧ OmegaRealCylinderTraceOf hq root U f := by
  let X := omegaPrimitiveTrace_formMC b root hq hp hpos p hb A hA m hc he
  let Y := MC.transfer (omegaHaarFormNorm_dom hq hp) X
  let f := omegaHaarFormEmbed hq hp (cls X)
  refine ⟨f,⟨X,rfl,hb⟩,?_⟩
  apply omegaRealTrace_uniformApprox_limit hq root U A (fun n => Energy.embed Q (p n)) f hA
  intro k
  obtain ⟨N,hN⟩ := hU k
  let n := TreeN.maxN (Y.mod k) N
  refine ⟨n,?_,hN n (TreeN.le_maxN_right (Y.mod k) N)⟩
  exact Energy.density Y k n (TreeN.le_maxN_left (Y.mod k) N)

end

end Rootless
end LocalStar
