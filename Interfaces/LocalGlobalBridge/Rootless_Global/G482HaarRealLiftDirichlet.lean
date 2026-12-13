import Rootless_Global.G481HaarRealLiftTrace
import Rootless_Global.G409RealNullClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaRealPotential_add_sub_cancel (A B V : OmegaNode TreeN.zero → TreeR QStar) :
    (fun v => (A v + V v) + -(B v + V v)) = fun v => A v + -B v := by
  funext v
  rw [neg_add, add_add_add_comm, add_neg_cancel, add_zero]

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (X : MC (omegaHaarFormNorm _ hq hp)) (hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n))
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
variable (V : OmegaNode TreeN.zero → TreeR QStar)
variable (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
include hV

theorem omegaHaarRealLiftMC_variation_lower (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => omegaHaarRealLiftMC b root hq hp X hX z label hl v + V v) F ≤ M)
    (H : List (OmegaOrientedEdge TreeN.zero)) (hH : NodupL H) :
    omegaHaarFormEnergyValue hq hp (cls X) + omegaRealEnergyOn V H ≤ M := by
  let U := omegaHaarRealLiftMC b root hq hp X hX z label hl
  let A := fun n v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)
  obtain ⟨B,hB⟩ := TreeR.archimedean M
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨j,hj⟩ := omegaRealEnergyOn_perturbation_uniform (natCast B) (natCast_nonneg (K := QStar) B) k
  have hstage : ∀ n, TreeN.PathLE (X.mod j) n →
      TreeR.ofQ (omegaHaarFiniteEnergyPair (X.seq n) (X.seq n)) + omegaRealEnergyOn V H ≤ M + TreeR.ofQ (eps (K := QStar) k) := by
    intro n hn
    let R := omegaHaarFiniteLift b root (X.seq n)
    let e := omegaHaarFiniteEnergyPair (X.seq n) (X.seq n)
    have hR : omegaEnergyBound TreeN.zero R e := (omegaHaarFiniteLift_energy_pair b root (X.seq n) (hX n) hq z label hl).1
    have hupper : TreeR.IsUpperBound (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (R v) + V v)) (M + TreeR.ofQ (eps (K := QStar) k)) := by
      intro a ha
      obtain ⟨F,hF,rfl⟩ := ha
      have hErr : omegaRealEnergyOn (fun v => (A n v + V v) + -(U v + V v)) F ≤ TreeR.ofQ (eps (K := QStar) j) := by
        rw [omegaRealPotential_add_sub_cancel]
        exact omegaHaarRealLiftMC_stage_difference_reverse b root hq hp X hX z label hl j n hn F hF
      exact TreeR.le_trans (hj (fun v => A n v + V v) (fun v => U v + V v) F
        (TreeR.le_trans (hM F hF) (TreeR.le_of_lt hB)) hErr) (TreeR.add_le_add_right _ (hM F hF))
    have hpair := (omegaRealDenseVariation_upperBounds_iff root _ R V e hR
      (fun v _ => omegaHaarFiniteLift_selectedKirchhoff b root v (X.seq n) (hX n) z label hl) hV _).mp hupper
    apply omegaConverges_le_of_eventual_bound _ _ _
      (TreeR.converges_add (omegaHaarLiftCutEnergy_converges b root root (X.seq n) (hX n) hq z label hl)
        (omegaRealConverges_constant (omegaRealEnergyOn V H))) TreeN.zero
    intro D _
    let G := omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) D
    exact hpair _ ⟨G,H,omegaSectorEdgeCut_nodup _ _ _ _,hH,rfl⟩
  exact omegaConverges_le_of_eventual_bound _ _ _
    (TreeR.converges_add (omegaHaarFormEnergyValue_stage_converges hq hp X)
      (omegaRealConverges_constant (omegaRealEnergyOn V H))) (X.mod j) hstage

theorem omegaHaarRealLiftMC_variation_upper (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => omegaHaarRealLiftMC b root hq hp X hX z label hl v + V v) F ≤
      omegaHaarFormEnergyValue hq hp (cls X) + M := by
  let U := omegaHaarRealLiftMC b root hq hp X hX z label hl
  let A := fun n v => TreeR.ofQ (omegaHaarFiniteLift b root (X.seq n) v)
  have hc : TreeR.ConvergesTo (fun n => omegaRealEnergyOn (fun v => A n v + V v) F)
      (omegaRealEnergyOn (fun v => U v + V v) F) := by
    apply omegaRealEnergyOn_pointwise_converges
    intro e _
    exact ⟨TreeR.converges_add (omegaHaarRealLiftMC_pointwise b root hq hp X hX z label hl e.1) (omegaRealConverges_constant _),
      TreeR.converges_add (omegaHaarRealLiftMC_pointwise b root hq hp X hX z label hl (omegaStep TreeN.zero e.1 e.2)) (omegaRealConverges_constant _)⟩
  apply omegaConverges_le_of_pointwise _ _ _ _ hc
    (TreeR.converges_add (omegaHaarFormEnergyValue_stage_converges hq hp X) (omegaRealConverges_constant M))
  intro n
  let R := omegaHaarFiniteLift b root (X.seq n)
  let e := omegaHaarFiniteEnergyPair (X.seq n) (X.seq n)
  have hR : omegaEnergyBound TreeN.zero R e := (omegaHaarFiniteLift_energy_pair b root (X.seq n) (hX n) hq z label hl).1
  have hpair : TreeR.IsUpperBound (OmegaRealPairEnergySamples R V) (TreeR.ofQ e + M) := by
    intro a ha
    obtain ⟨G,H,hG,hH,rfl⟩ := ha
    exact TreeR.add_le_add (TreeR.ofQ_le_ofQ (hR G hG)) (hM H hH)
  have hu := (omegaRealDenseVariation_upperBounds_iff root _ R V e hR
    (fun v _ => omegaHaarFiniteLift_selectedKirchhoff b root v (X.seq n) (hX n) z label hl) hV _).mpr hpair
  exact hu _ ⟨F,hF,rfl⟩

theorem omegaHaarRealLiftMC_variation_exact (eV : TreeR QStar)
    (heV : TreeR.IsLUB (OmegaRealSampleEnergySet V) eV) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => omegaHaarRealLiftMC b root hq hp X hX z label hl v + V v))
      (omegaHaarFormEnergyValue hq hp (cls X) + eV) := by
  constructor
  · intro a ha
    obtain ⟨F,hF,rfl⟩ := ha
    exact omegaHaarRealLiftMC_variation_upper b root hq hp X hX z label hl V hV eV
      (fun G hG => heV.1 _ ⟨G,hG,rfl⟩) F hF
  · intro M hM
    rw [add_comm]
    apply omegaReal_add_le_of_le_sub
    apply heV.2
    intro a ha
    obtain ⟨H,hH,rfl⟩ := ha
    apply omegaReal_le_sub_of_add_le
    rw [add_comm]
    exact omegaHaarRealLiftMC_variation_lower b root hq hp X hX z label hl V hV M
      (fun F hF => hM _ ⟨F,hF,rfl⟩) H hH

end

theorem omegaHaarRealLift_variation_lower (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (V : OmegaNode TreeN.zero → TreeR QStar) (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => omegaHaarRealLift b root hq hp z label hl x v + V v) F ≤ M)
    (H : List (OmegaOrientedEdge TreeN.zero)) (hH : NodupL H) :
    omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) + omegaRealEnergyOn V H ≤ M := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_variation_lower b root hq hp _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl V hV M hM H hH

theorem omegaHaarRealLift_variation_minimum (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (V : OmegaNode TreeN.zero → TreeR QStar) (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => omegaHaarRealLift b root hq hp z label hl x v + V v) F ≤ M) :
    omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) ≤ M := by
  have h := omegaHaarRealLift_variation_lower b root hq hp z label hl x V hV M hM [] (by trivial)
  change omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) + 𝟘 ≤ M at h
  rw [add_zero] at h
  exact h

theorem omegaHaarRealLift_variation_unique (b : TreeN) (root anchor : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (V : OmegaNode TreeN.zero → TreeR QStar) (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (ha : V anchor = 𝟘)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => omegaHaarRealLift b root hq hp z label hl x v + V v) F ≤
      omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)) : ∀ v, V v = 𝟘 := by
  let E := omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)
  have hzero : OmegaRealZeroEnergy V := by
    intro H hH
    have h := omegaHaarRealLift_variation_lower b root hq hp z label hl x V hV E hM H hH
    have hh := TreeR.add_le_add_left (-E) h
    rw [← add_assoc,neg_add_cancel,zero_add] at hh
    exact hh
  intro v
  exact ((omegaRealZeroEnergy_iff_constant V anchor).mp hzero v).trans ha

theorem omegaHaarRealLift_variation_exact (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (V : OmegaNode TreeN.zero → TreeR QStar) (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (eV : TreeR QStar) (heV : TreeR.IsLUB (OmegaRealSampleEnergySet V) eV) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => omegaHaarRealLift b root hq hp z label hl x v + V v))
      (omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) + eV) := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_variation_exact b root hq hp _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl V hV eV heV

theorem omegaHaarRealLift_null_variation_minimum (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (hout : ∀ v, ¬ OmegaInCone TreeN.zero root v → V v = 𝟘)
    (hside : OmegaRealSelectedSideConstant root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (htail : OmegaRealTailTight V)
    (hnull : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V)
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => omegaHaarRealLift b root hq hp z label hl x v + V v) F ≤ M) :
    omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x) ≤ M :=
  omegaHaarRealLift_variation_minimum b root hq hp z label hl x V
    (omegaSelectedRealNull_dense root (TreeN.succ b) hpos V hout hside htail hnull) M hM

theorem omegaRealZeroEnergy_meanSquareNull_zero (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode TreeN.zero) (V : OmegaNode TreeN.zero → TreeR QStar)
    (he : OmegaRealZeroEnergy V) (hn : OmegaSelectedRealMeanSquareNull root q V) : ∀ v, V v = 𝟘 := by
  have hc := (omegaRealZeroEnergy_iff_constant V root).mp he
  have hz : V root * V root ≤ 𝟘 := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨N,hN⟩ := hn k
    have h := hN N (TreeN.le_refl N)
    have hf : (fun w : Word (Child q) => V (omegaSelectedWordNode TreeN.zero root w)) = fun _ => V root :=
      funext (fun w => hc _)
    rw [hf,omegaRealCylinderPair_constant q N hq] at h
    rw [zero_add]
    exact h
  have hr := (omegaReal_square_eq_zero_iff (V root)).mp (TreeR.le_antisymm hz (omegaReal_square_nonneg (V root)))
  intro v
  exact (hc v).trans hr

theorem omegaHaarRealLift_null_variation_unique (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (V : OmegaNode TreeN.zero → TreeR QStar) (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
    (hn : OmegaSelectedRealMeanSquareNull root (TreeN.succ (TreeN.succ b)) V)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn (fun v => omegaHaarRealLift b root hq hp z label hl x v + V v) F ≤
      omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)) : ∀ v, V v = 𝟘 := by
  let E := omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)
  apply omegaRealZeroEnergy_meanSquareNull_zero _ hq root V _ hn
  intro H hH
  have h := omegaHaarRealLift_variation_lower b root hq hp z label hl x V hV E hM H hH
  have hh := TreeR.add_le_add_left (-E) h
  rw [← add_assoc,neg_add_cancel,zero_add] at hh
  exact hh

end Rootless
end LocalStar
