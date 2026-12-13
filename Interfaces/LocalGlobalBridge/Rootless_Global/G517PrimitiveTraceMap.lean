import Rootless_Global.G516HaarLiftIntrinsicTruncation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
variable (D : OmegaPrimitiveTruncationData root U)
local notation "A" => (fun n v => TreeR.ofQ (omegaPrimitiveTruncationStage root U D n v))

theorem omegaPrimitiveTruncation_pairEnergy (k i n : TreeN)
    (hi : TreeN.PathLE (TreeN.succ k) i) (hn : TreeN.PathLE (TreeN.succ k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => A i v + -A n v) F ≤ TreeR.ofQ (epsq k) := by
  have h := omegaRealEnergyOn_difference_triangle (A i) (A n) U F
  have hh := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (Energy.le_epsq_mono ((omegaPrimitiveTruncationStage_error root U D i).2 F hF) hi))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (Energy.le_epsq_mono ((omegaPrimitiveTruncationStage_error root U D n).2 F hF) hn))
  have ht : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by rw [TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl
  rw [ht,← TreeR.ofQ_mul,← TreeR.ofQ_add] at hh
  exact TreeR.le_trans h (TreeR.le_trans hh (TreeR.ofQ_le_ofQ (Energy.two_epsq_le k)))

theorem omegaPrimitiveTruncation_pairAnchor (k i n : TreeN)
    (hi : TreeN.PathLE (TreeN.succ k) i) (hn : TreeN.PathLE (TreeN.succ k) n) :
    (A i root + -A n root) * (A i root + -A n root) ≤ TreeR.ofQ (epsq k) := by
  let x := A i root + -U root
  let y := A n root + -U root
  have h := omegaReal_square_triangle x (-y)
  have he : x + -y = A i root + -A n root := CRing.sub_sub_sub_cancel _ _ _
  rw [he,neg_mul_neg] at h
  have hh := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (Energy.le_epsq_mono (omegaPrimitiveTruncationStage_error root U D i).1 hi))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (Energy.le_epsq_mono (omegaPrimitiveTruncationStage_error root U D n).1 hn))
  have ht : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by rw [TreeR.ofQ_add,TreeR.ofQ_one] <;> rfl
  rw [ht,← TreeR.ofQ_mul,← TreeR.ofQ_add] at hh
  exact TreeR.le_trans h (TreeR.le_trans hh (TreeR.ofQ_le_ofQ (Energy.two_epsq_le k)))

end

def omegaPrimitiveTraceStageMod (q : TreeN) (k : TreeN) : TreeN :=
  TreeN.maxN (TreeN.succ k) (TreeN.maxN (TreeN.succ (TreeN.succ k))
    (TreeN.succ (omegaCylinderTraceModulus (inv (natCast q + -(𝟙 : QStar))) (TreeN.succ k))))

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (U : OmegaNode TreeN.zero → TreeR QStar) (D : OmegaPrimitiveTruncationData root U)
local notation "q" => TreeN.succ (TreeN.succ b)
local notation "A" => (fun n v => TreeR.ofQ (omegaPrimitiveTruncationStage root U D n v))
local notation "C" => omegaPrimitiveTruncationCode q root U D
local notation "p" => (fun n => omegaCylinderCodePot hq (C n))
local notation "m" => omegaPrimitiveTraceStageMod q

include hq hpos in
theorem omegaPrimitiveTruncation_pairCylinder (k i n : TreeN)
    (hi : TreeN.PathLE (m k) i) (hn : TreeN.PathLE (m k) n) (H : TreeN) :
    omegaRealCylinderPair q H
      (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A n (omegaSelectedWordNode TreeN.zero root w))
      (fun w => A i (omegaSelectedWordNode TreeN.zero root w) + -A n (omegaSelectedWordNode TreeN.zero root w)) ≤ TreeR.ofQ (epsq k) := by
  let j := omegaCylinderTraceModulus (inv (natCast q + -(𝟙 : QStar))) (TreeN.succ k)
  apply omegaRealCylinder_small_explicit q hq hpos root k (fun v => A i v + -A n v)
  · exact omegaPrimitiveTruncation_pairAnchor root U D (TreeN.succ k) i n
      (TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_right hi))
      (TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_right hn))
  · intro F hF
    exact TreeR.le_trans (omegaPrimitiveTruncation_pairEnergy root U D j i n
      (TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_right hi))
      (TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_right hn)) F hF)
      (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps j))

def omegaPrimitiveTruncation_formMC : MC (omegaHaarFormNorm q hq hp) :=
  omegaPrimitiveTrace_formMC b root hq hp hpos p
    (fun n => omegaHaarWordPot_balanced (omegaLevelHaarAnalyze _ hq (C n).depth (C n).data)) A
    (fun n => omegaRealTrace_of_stableCylinderCode hq root (C n) (A n)
      (fun j w hw => congrArg TreeR.ofQ (omegaPrimitiveTruncationStage_stable q root U D n j w hw))) m
    (fun k i n hi hn H => omegaPrimitiveTruncation_pairCylinder b root hq hpos U D k i n hi hn H)
    (fun k i n hi hn F hF => omegaPrimitiveTruncation_pairEnergy root U D k i n
      (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hn) F hF)

theorem omegaPrimitiveTruncation_formMC_balanced (n : TreeN) :
    OmegaHaarFiniteBalanced ((omegaPrimitiveTruncation_formMC b root hq hp hpos U D).seq n) :=
  omegaHaarWordPot_balanced (omegaLevelHaarAnalyze _ hq (C n).depth (C n).data)

theorem omegaPrimitiveTruncation_formMC_trace :
    OmegaRealCylinderTraceOf hq root U
      (omegaHaarFormEmbed hq hp (cls (omegaPrimitiveTruncation_formMC b root hq hp hpos U D))) := by
  let X := omegaPrimitiveTruncation_formMC b root hq hp hpos U D
  let Y := MC.transfer (omegaHaarFormNorm_dom hq hp) X
  apply omegaRealTrace_uniformApprox_limit hq root U A
    (fun n => Energy.embed (omegaHaarWeightedForm q hq) (p n)) _
    (fun n => omegaRealTrace_of_stableCylinderCode hq root (C n) (A n)
      (fun j w hw => congrArg TreeR.ofQ (omegaPrimitiveTruncationStage_stable q root U D n j w hw)))
  intro k
  let j := omegaCylinderTraceModulus (inv (natCast q + -(𝟙 : QStar))) (TreeN.succ k)
  let n := TreeN.maxN (Y.mod k) (TreeN.maxN (TreeN.succ k) j)
  refine ⟨n,Energy.density Y k n (TreeN.le_maxN_left _ _),?_⟩
  intro H
  rw [omegaRealCylinder_sub_reverse H (fun w => U (omegaSelectedWordNode TreeN.zero root w))
    (fun w => A n (omegaSelectedWordNode TreeN.zero root w))]
  apply omegaRealCylinder_small_explicit q hq hpos root k (fun v => A n v + -U v)
  · exact Energy.le_epsq_mono (omegaPrimitiveTruncationStage_error root U D n).1
      (TreeN.le_trans (TreeN.le_maxN_left (TreeN.succ k) j) (TreeN.le_maxN_right (Y.mod k) _))
  · intro F hF
    exact TreeR.le_trans (Energy.le_epsq_mono ((omegaPrimitiveTruncationStage_error root U D n).2 F hF)
      (TreeN.le_trans (TreeN.le_maxN_right (TreeN.succ k) j) (TreeN.le_maxN_right (Y.mod k) _)))
      (TreeR.ofQ_le_ofQ (Energy.epsq_le_eps j))

end

end Rootless
end LocalStar
