import Rootless_Global.G502PrimitiveFormRecovery

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealCylinder_small_explicit (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hpos : (𝟘 : QStar) < natCast q + -𝟙) (root : OmegaNode TreeN.zero) (k : TreeN)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hroot : U root * U root ≤ TreeR.ofQ (epsq (TreeN.succ k)))
    (hE : ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F → omegaRealEnergyOn U F ≤
      TreeR.ofQ (eps (K := QStar) (omegaCylinderTraceModulus (inv (natCast q + -𝟙)) (TreeN.succ k)))) :
    ∀ H, omegaRealCylinderPair q H (fun w => U (omegaSelectedWordNode TreeN.zero root w))
      (fun w => U (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (epsq k) := by
  intro H
  let l := TreeN.succ k
  let a : QStar := inv (natCast q + -𝟙)
  let j := omegaCylinderTraceModulus a l
  have ha : 𝟘 ≤ a := le_of_lt (inv_pos hpos)
  let g := fun w : Word (Child q) => U root + -U (omegaSelectedWordNode TreeN.zero root w)
  have hd := omegaRealCylinder_rootDifference_window_bound q hq root U H
  have hw := omegaSectorWindowWeight_bound q hq hpos TreeN.zero H
  have hz : omegaSectorCylinderWeight q TreeN.zero = 𝟙 := inv_one
  rw [hz,one_mul] at hw
  have hE' := hE (omegaSectorWindowEdges q TreeN.zero root TreeN.zero H) (omegaSectorWindowEdges_nodup _ _ _ _ _)
  have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (omegaSectorWindowWeight_nonneg q hq TreeN.zero H)) hE'
  have h₂ := TreeR.ofQ_le_ofQ (TOField.mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) j) hw)
  change TreeR.ofQ (omegaSectorWindowWeight q TreeN.zero H * eps j) ≤ TreeR.ofQ (a * eps j) at h₂
  rw [TreeR.ofQ_mul (omegaSectorWindowWeight q TreeN.zero H) (eps j)] at h₂
  have hj := omegaCylinderTraceModulus_bound a ha l j (TreeN.le_refl j)
  have hg : omegaRealCylinderPair q H g g ≤ TreeR.ofQ (epsq l) :=
    TreeR.le_trans hd (TreeR.le_trans h₁ (TreeR.le_trans h₂ (TreeR.ofQ_le_ofQ hj)))
  have he : (fun w : Word (Child q) => U (omegaSelectedWordNode TreeN.zero root w)) = fun w => U root + -g w := by
    funext w
    dsimp only [g]
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  rw [he]
  have ht := omegaRealCylinderPair_triangle q H hq (fun _ => U root) (fun w => -g w)
  rw [omegaRealCylinderPair_constant q H hq,omegaRealCylinderPair_neg_self] at ht
  have hb := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hroot)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hg)
  have htwo : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by rw [TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl
  rw [htwo,← TreeR.ofQ_mul,← TreeR.ofQ_add] at hb
  exact TreeR.le_trans ht (TreeR.le_trans hb (TreeR.ofQ_le_ofQ (Energy.two_epsq_le k)))

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
local notation "q" => TreeN.succ (TreeN.succ b)
local notation "Q" => omegaHaarWeightedForm q hq
include hpos

theorem omegaPrimitiveTrace_formDomain_of_strongApprox
    (p : TreeN → FinPot q) (hb : ∀ n, OmegaHaarFiniteBalanced (p n))
    (A : TreeN → OmegaNode TreeN.zero → TreeR QStar) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hA : ∀ n, OmegaRealCylinderTraceOf hq root (A n) (Energy.embed Q (p n))) (m : TreeN → TreeN)
    (hm : ∀ k n, TreeN.PathLE (m k) n →
      (A n root + -U root) * (A n root + -U root) ≤ TreeR.ofQ (epsq k) ∧
      ∀ F, NodupL F → omegaRealEnergyOn (fun v => A n v + -U v) F ≤ TreeR.ofQ (epsq k)) :
    ∃ f : OmegaHaarCompletion q hq, OmegaHaarTrackedFormDomain hq hp f ∧ OmegaRealCylinderTraceOf hq root U f := by
  let a : QStar := inv (natCast q + -𝟙)
  let j := fun k => omegaCylinderTraceModulus a (TreeN.succ k)
  let s := fun k => TreeN.maxN (m (TreeN.succ k)) (TreeN.maxN (m (TreeN.succ (TreeN.succ k))) (m (TreeN.succ (j k))))
  have hpairE : ∀ k i n, TreeN.PathLE (m (TreeN.succ k)) i → TreeN.PathLE (m (TreeN.succ k)) n → ∀ F, NodupL F →
      omegaRealEnergyOn (fun v => A i v + -A n v) F ≤ TreeR.ofQ (epsq k) := by
    intro k i n hi hn F hF
    have h := omegaRealEnergyOn_difference_triangle (A i) (A n) U F
    have hh := TreeR.add_le_add
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ((hm _ i hi).2 F hF))
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg ((hm _ n hn).2 F hF))
    have htwo : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by rw [TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl
    rw [htwo,← TreeR.ofQ_mul,← TreeR.ofQ_add] at hh
    exact TreeR.le_trans h (TreeR.le_trans hh (TreeR.ofQ_le_ofQ (Energy.two_epsq_le k)))
  have hpairR : ∀ k i n, TreeN.PathLE (m (TreeN.succ k)) i → TreeN.PathLE (m (TreeN.succ k)) n →
      (A i root + -A n root) * (A i root + -A n root) ≤ TreeR.ofQ (epsq k) := by
    intro k i n hi hn
    let x := A i root + -U root
    let y := A n root + -U root
    have h := omegaReal_square_triangle x (-y)
    have he : x + -y = A i root + -A n root := CRing.sub_sub_sub_cancel _ _ _
    rw [he,neg_mul_neg] at h
    have hh := TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hm _ i hi).1)
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hm _ n hn).1)
    have htwo : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by rw [TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl
    rw [htwo,← TreeR.ofQ_mul,← TreeR.ofQ_add] at hh
    exact TreeR.le_trans h (TreeR.le_trans hh (TreeR.ofQ_le_ofQ (Energy.two_epsq_le k)))
  apply omegaPrimitiveTrace_formDomain_of_approximants b root hq hp hpos p hb A U hA s
  · intro k i n hi hn
    apply omegaRealCylinder_small_explicit q hq hpos root k (fun v => A i v + -A n v)
    · exact hpairR (TreeN.succ k) i n (TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_right hi))
        (TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_right hn))
    · intro F hF
      exact TreeR.le_trans (hpairE (j k) i n (TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_right hi))
        (TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_right hn)) F hF) (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps _))
  · intro k i n hi hn F hF
    exact hpairE k i n (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hn) F hF
  · intro k
    let N := TreeN.maxN (m (TreeN.succ k)) (m (j k))
    refine ⟨N,fun n hn H => ?_⟩
    have h := omegaRealCylinder_small_explicit q hq hpos root k (fun v => A n v + -U v)
      (hm (TreeN.succ k) n (TreeN.le_of_maxN_le_left hn)).1
      (fun F hF => TreeR.le_trans ((hm (j k) n (TreeN.le_of_maxN_le_right hn)).2 F hF)
        (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps _))) H
    rw [omegaRealCylinder_sub_reverse H (fun w => U (omegaSelectedWordNode TreeN.zero root w))
      (fun w => A n (omegaSelectedWordNode TreeN.zero root w))]
    exact h

end

end Rootless
end LocalStar
